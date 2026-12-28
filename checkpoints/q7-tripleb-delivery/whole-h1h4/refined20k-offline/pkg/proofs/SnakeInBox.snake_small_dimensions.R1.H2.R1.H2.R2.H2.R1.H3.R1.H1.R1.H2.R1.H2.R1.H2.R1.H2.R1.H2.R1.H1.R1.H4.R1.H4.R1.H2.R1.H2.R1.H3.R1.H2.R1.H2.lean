import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b635c69853)) (.fork (leaf 0xda1ac2682d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1de2c4578a7) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1d239c638a7)) (.fork (leaf 0x1a625c49883) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb1d5c2b6)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b634c6585b)) (.fork (leaf 0x1ee1dc39837) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x720dc1a833)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023c4688b1)) (.fork (leaf 0x1c22844f821) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xd1d9c244)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2402803004003004)) (.fork (leaf 0x1622b448831) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1f23a473869)) (.fork (leaf 0x1b22844c889) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xc2d7e23c)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2023846c8a1)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc214426811) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f62f45d89b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22a453889) (leaf 0x145683286))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xdf5b736c)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 9 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 5 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 13 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba35462855)) (.fork (leaf 0xde1ac2782f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xca13424845) (leaf 0x5)) (.fork (leaf 0x1622bc568a9) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x125e44274))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xb9d6c236)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x14624c41803) (leaf 0x10c611266))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xda1ac32863)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xd8daa248)) (leaf 0x1be344678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b235464859)) (.fork (leaf 0xf21d432835) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x13e25c0f817)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1da3946686d)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xc9d8c240)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ca38c52865)) (.fork (leaf 0x19e2bc4780f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1da394668c5)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1458da))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x128820)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 11 5 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 7 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xe21bc3584f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ce38c63867)) (.fork (leaf 0x10f195) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xb5d64234)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x104a07) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xea1942a845)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ea3cc59873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x141852))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xd55a3246)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf21d439835) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x12222408809)) (.fork (leaf 0x1762dc59893) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f23a472869)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13e84c))) (.fork (.fork (leaf 0xce19431823) (leaf 0xc658523e)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e639471863)) (.fork (leaf 0x19e2444788b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x17a2ec568ab)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x148689288))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xe2dbe24e)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 1 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 10 5 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 6 3 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 14 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be3646b897)) (.fork (leaf 0x1e61d439863) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x6604c)) (.fork (leaf 0x1822c457891) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d239c728c9)) (.fork (leaf 0x13225c4a889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x11d88a)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1922a444809) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1da3345688d)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdc5b1360)) (leaf 0x1de33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba36c6585b)) (.fork (leaf 0x108175) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x15a29416825)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fe3bc738af)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd219431845) (leaf 0xcdd94242)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16228448889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ea3cc6a8d3)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1da2f45682d) (leaf 0x14685c))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xe75c738c)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 12 5 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 8 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 15 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e636c698c3)) (.fork (leaf 0x10216d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc611421803) (leaf 0x110a1f)) (.fork (leaf 0x15e29c4782f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1de39c71867)) (.fork (leaf 0x1aa2d44a893) (leaf 0x139842))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x11a804)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1021e43b869) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ee2dc53837) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1f63d4798d3)) (.fork (leaf 0x16629c51883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x123816)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x101147) (leaf 0x11620c05803)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17627c4d88b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xc4581300)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ce394718a3)) (.fork (leaf 0x19a2b44888d) (leaf 0x13583a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d22c454889) (leaf 0x146685286))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xe0dba24c)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 5 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 13 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021c436869) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x4e01c)) (.fork (leaf 0x1622bc56831) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xbcd722e2)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15224444809) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023c440871)) (.fork (leaf 0x1f22e45b899) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xdb5af24a)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1f637c6e8db)) (.fork (leaf 0xea1942a835) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xcbd9031e)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1a224447889) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ee39c6b8c7)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17a2b45288d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe65c5388)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 3 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 12 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 7 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 15 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b235462855)) (.fork (leaf 0xde1ac3382f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023e478881)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee39c638a7)) (.fork (leaf 0x16e27c4c897) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb7d68236)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ba36c6685d)) (.fork (leaf 0x20220430841) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xde1ac2784b)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x124818)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1f23646b859)) (.fork (leaf 0xea1cc32835) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb214424809) (leaf 0xba1340e80d)) (.fork (leaf 0x1e62dc59893) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17e2844f897) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xc7d8830e)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d2394718a5)) (.fork (leaf 0x15e27c4788b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ea3cc5a8b3)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1762b45588b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xe3dc024e)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 2 2 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 6 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 14 6 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1e61cc31853) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x10c145) (leaf 0x7506a)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1422644a889) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xc0d7a2f2)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be35c4f85f)) (.fork (leaf 0x15623c45883) (leaf 0x110619268))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2ec5989b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x143856))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdd5b3364)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be36c6985b)) (.fork (leaf 0xfe1dc39867) (leaf 0x131832))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xda1ac1682b)) (.fork (leaf 0x17e2dc59837) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1de33c5786f)) (.fork (leaf 0x1822844f891) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x122814)) (leaf 0x1da344668cb)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1de3a473867)) (.fork (leaf 0x12e25449883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ea3cc728e3)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15069928c))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1298a2)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(filled h 52 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 4 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [94, 89, 77] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 12 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e635c69893)) (.fork (leaf 0xda1942682d) (leaf 0x12a824))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1de2fc588af) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1d239c53867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xb2d5e2ba)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1ee1dc33837) (leaf 0x106e06262))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x16629451883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xd259d338)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762d4598a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1d239c54869)) (.fork (leaf 0x17627c4d893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xc357f2fc)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e639c728e3)) (.fork (leaf 0x19a2444688b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe214426811) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1d22a452889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xe05b924c)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 5 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 13 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x108a0f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xca15426845) (leaf 0x7)) (.fork (leaf 0x1622bc56891) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xbbd702de)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x18628c41803) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xde1ac33863)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1e634c59873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1428d4))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xd9dac248)) (leaf 0x1de344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1d432835) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb613425843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17a2d459895) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1be27c4781f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xcad8e240)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da39462865)) (.fork (leaf 0x14224447889) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1be35c678c7)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xe5dc4250)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 11 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 7 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 15 3 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfe1bc35867) (leaf 0x12b826))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023fc60881)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de39c638a7)) (.fork (leaf 0x16e2644b893) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xb6d66234)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xa213c2684b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f63dc79873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd5da4346)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1d439835) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x15222414809)) (.fork (leaf 0x1762dc59833) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239454869)) (.fork (leaf 0x1be2844f89b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd619431843) (leaf 0xc758723e)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e639c718a3)) (.fork (leaf 0x19e27c4888f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1722dc5a8b3)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15e2b45582b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xe35bf24e)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 1 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 10 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 6 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 14 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ae34c63897)) (.fork (leaf 0x1e61dc39863) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x102145) (leaf 0x72064)) (.fork (leaf 0x1622bc48831) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d239c72869)) (.fork (leaf 0x1722644b889) (leaf 0x13c848))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xbfd782ee)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be35c6785f)) (.fork (leaf 0x13623445883) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdcdb2362)) (leaf 0x1be33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f63746d85b)) (.fork (leaf 0xf21dc39837) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x7e0dc17827)) (.fork (leaf 0x17a2d452835) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c22844f899) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xced96242)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1a22c448889) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xe7dc838e)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 4 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 12 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 8 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 15 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1aa34c62895)) (.fork (leaf 0x10616d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee39c71867)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xb4d62234)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xba15426845)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1c62cc51883) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xd45a1246)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21d439865) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x14620c11803)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x11f80e)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e6394718c3)) (.fork (leaf 0x13e2444788b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee39c5b8a7)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x144858))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x12789e)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 1 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 10 3 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x5b036)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x10d197) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xbdd742e6)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15226444809) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023f44087d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xdbdb035e)) (leaf 0x1de37c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1ea1d432835) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x14227c1081f)) (.fork (leaf 0x1722d452835) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e23bc678af)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x121892)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16224446889) (leaf 0x13783e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1b235c6a8d3)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1da2f45688d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe6dc638a)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 3 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 12 4 (by decide))⟩,(up h 103 [101, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 15 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ea3646a855)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023c460881)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x125643274))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xb8d6a236)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x14622c41803) (leaf 0x133836))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd7da8248)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c23646a899)) (.fork (leaf 0xea1cc2a835) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xea1541a815)) (.fork (leaf 0x1e62ec59893) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13e26c4b81f) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe619431823) (leaf 0x120810)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13683c))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1f63cc5d8b3)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762bc5588b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0xe45c124e)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 2 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 11 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(inc h 14 7 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1e61cc29833) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2102202402803004)) (.fork (leaf 0x1822c456891) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b22644a889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x11e80c)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023846e8d1)) (.fork (leaf 0x19626c45883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1be35c4f897)) (.fork (leaf 0x17a2ec5983b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1622a453889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdedb624c)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be36c6585b)) (.fork (leaf 0xee1cc33837) (leaf 0x105603262))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2cc4b837) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023c4778d1)) (.fork (leaf 0x14227c48821) (leaf 0x1408d0))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xd0d9a244)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x13625c49883) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb0d5a2b2)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14785e))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xe9dcc252)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 13 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 9 3 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 16 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e635c698c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622bc5382f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1d239c63867)) (.fork (leaf 0x1a62cc49883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb255d2b8)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f636c6985b)) (.fork (leaf 0xfe1dc33837) (leaf 0x106605262))) (.fork (.fork (leaf 0xda17426845) (leaf 0xea1cc1a833)) (.fork (leaf 0x17e2dc4b837) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14e29451883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xd1d9c336)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x640a813024043084)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1d239c64869)) (.fork (leaf 0x1b22e44c889) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xc357f23c)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15a2444688b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1f636c5d89b)) (.fork (leaf 0x17e2ec598ab) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622a452889) (leaf 0x145683504))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xdfdb824c)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 9 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 5 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 13 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ea3746a855)) (.fork (leaf 0xde19c2782f) (leaf 0x12c828))) (.fork (.fork (leaf 0xca15424845) (leaf 0x85)) (.fork (leaf 0x1822c4578ad) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x126645274))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xba56d236)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x18624c41803) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xea1cc32863)) (.fork (leaf 0x1822e45b899) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1e638c59873)) (.fork (leaf 0x1ca2b452825) (leaf 0x142854))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xd95ab248)) (leaf 0x1a233c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1f23646a899)) (.fork (leaf 0xf21d42a835) (leaf 0x130830))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x4207c0e81b)) (.fork (leaf 0x10f1b3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1da3945686d)) (.fork (leaf 0x17e27c4b88f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xca58d240)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x12223c46889) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1ea3946a8c5)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622b45288d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1288a0)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 11 6 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 7 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba3646a855)) (.fork (leaf 0xe21bc3582f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023fc78881)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ce38c53867)) (.fork (leaf 0x13e2644b893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xb6565234)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021f43a86d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xde19c27847)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xd5da4246)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1d439865) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1322240c809)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1d239464869)) (.fork (leaf 0x14227c4d897) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xc6d8623e)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e639c718c3)) (.fork (leaf 0x15e27c4888f) (leaf 0x114621440))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17e2ec578ab)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15e2b45588b) (leaf 0x148689510))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xe2dbe37a)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 1 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 10 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 6 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 14 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b235c63897)) (.fork (leaf 0x1e61d439853) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x6a054)) (.fork (leaf 0x1e22c457891) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d239c728a9)) (.fork (leaf 0x1422644b889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xbf57723a)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be35c6789f)) (.fork (leaf 0x11e23445883) (leaf 0x134838))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1f22e45a899) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdcdb224a)) (leaf 0x1de33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f63746d89b)) (.fork (leaf 0xf21dc39867) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xea1941a825)) (.fork (leaf 0x17a2d452895) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1de39c678af)) (.fork (leaf 0x1822844f899) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xea19431845) (leaf 0xce595242)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1a228448889) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1be36c6b8d3)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xe7dc8250)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 4 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 12 6 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 8 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 15 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e636c69893)) (.fork (leaf 0x10316d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xb4561234)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1021e43a869) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x20230440841)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1f63d479873)) (.fork (leaf 0x1c629c51883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xda19422825) (leaf 0x123896)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x12620c09803)) (.fork (leaf 0x1762d459833) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23a472869)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xc4d82302)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ce39471863)) (.fork (leaf 0x19a2b44680d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1de39c578a7)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1d22e454889) (leaf 0x146685508))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x12781e)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 1 2 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 5 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x4f01e)) (.fork (leaf 0x1822c4578a9) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x128649276))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xbd5732e4)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19224444809) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023e440879)) (.fork (leaf 0x1722dc4c839) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xde19c23827) (leaf 0xdbdb024a)) (leaf 0x19e32c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be3746d89b)) (.fork (leaf 0x1ea1d432855) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16a2cc52835) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e23bc738af)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x121812)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x14224446889) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1a233c668cb)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17a2b45282d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xe6dc6250)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 3 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(inc h 12 4 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 15 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea3646a895)) (.fork (leaf 0x1de1bc35867) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023e460881)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x124e42274))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb8569236)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x12622c41803) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722dc5a899) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x124898)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ea1d439865) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7a0d40e815)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13e26c4b88f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe619431843) (leaf 0xc8589310)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d239471865)) (.fork (leaf 0x19e27c4788b) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x17e2ec5b8b3)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762bc558a3) (leaf 0x14968b514))) (.fork (.fork (leaf 0x104169) (leaf 0xe3dc037e)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 2 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 6 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 1 (by decide)),(prev h 14 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1e61cc31833) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x79072)) (.fork (leaf 0x1622b454831) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e23a473869)) (.fork (leaf 0x1722644a889) (leaf 0x12c651278))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc157b2f4)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19623c45883) (leaf 0x110619430))) (.fork (.fork (leaf 0xc214426849) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15229c52889) (leaf 0x144681286))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12689c)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xfe1dc39837) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xde1ac1782b)) (.fork (leaf 0x16e2cc53837) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023c4778e9)) (.fork (leaf 0x1c22844f891) (leaf 0x140850))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x122894)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x16625449883) (leaf 0x138840))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee3cc738e3)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0xe95cb252)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 4 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 16 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e635c69853)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa611421803) (leaf 0x10ea1b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1de39c718c7)) (.fork (leaf 0x1aa2644a893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb355f2bc)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f636c6585b)) (.fork (leaf 0x106a0b) (leaf 0x107607262))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1722d41c835)) (.fork (leaf 0x16e29c4b837) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee3d479873)) (.fork (leaf 0x15629c51883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xd2d9e33a)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762d459893) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1b627c4d893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xc3d802fe)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ce394718c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1da394568a5)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1722c454889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xe05b9370)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(prev h 9 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 5 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 13 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021c437851) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x87)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13b846))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xbc5712e0)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1c237c6789f)) (.fork (leaf 0x13224444809) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xee1cc33863)) (.fork (leaf 0x1722dc54839) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x12589a)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be3746d8cb)) (.fork (leaf 0xfa1d42a835) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd613425843) (leaf 0xba16c0e81b)) (.fork (leaf 0x16a2cc52895) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da3345686d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xcb58f240)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16224447889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1de39c678c7)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1da2c45688d) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe65c5250)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 7 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 15 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b235462895)) (.fork (leaf 0xde1ac3384f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023f478881)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1de39c53867)) (.fork (leaf 0x1ae2644b893) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x11b806)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xda1ac2684b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd65a5348)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b235c64859)) (.fork (leaf 0xea1cc32855) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd212422809) (leaf 0x19222424809)) (.fork (leaf 0x1e62dc598a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14227c4b88f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd619431823) (leaf 0xc758730c)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ce38c51863)) (.fork (leaf 0x19e2bc4888f) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x17a2ec5a8b3)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3545a875)) (.fork (leaf 0x1762b4558a3) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xe35bf37c)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 10 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 6 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 14 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee35c69897)) (.fork (leaf 0x1e61dc39853) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x105145) (leaf 0x73066)) (.fork (leaf 0x1822c4568a9) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b22644b889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xc05792f0)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19623445883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16e2bc53827) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xdd5b324a)) (leaf 0x19e31c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xf21dc33837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xee19c1b827)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1fe3bc678af)) (.fork (leaf 0x14227c4c821) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xcf597242)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de3a4738a7)) (.fork (leaf 0x340580a012223846010) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1d239c728e3)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023e4748d9)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x129822)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 4 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 12 7 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 8 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xe21bc35867) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1de2fc5782f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ce38c638a7)) (.fork (leaf 0x10e195) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xb5563234)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x102a03) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xda19426845)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ea3cc69873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xd4da2246)) (leaf 0x1da3746688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21d439855) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb212423809) (leaf 0x18620c21803)) (.fork (leaf 0x1762dc598a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xce19431843) (leaf 0x11f88e)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e6394718a3)) (.fork (leaf 0x15e2444788b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1622bc568ab)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xe25bd24e)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 1 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 10 4 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 14 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xea1cc31853) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x5d03a)) (.fork (leaf 0x1622bc54831) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x110197) (leaf 0x12964b276))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11d80a)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be36c6789f)) (.fork (leaf 0x19226444809) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822e45a899) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e2bc538a3) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xdc5b124a)) (leaf 0x1be33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba36c6985b)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7a0d416825)) (.fork (leaf 0x1722d44a835) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xcd593242)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1a224446889) (leaf 0x1378be))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1ba36c6a8d3)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x17a2b44682d) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xe75c7250)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 12 5 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 8 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 15 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b23544a855)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x20238460881)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16e27c4b893) (leaf 0x125643484))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xb956b236)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba3546685d)) (.fork (leaf 0x18622c41803) (leaf 0x1338b6))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x20238440861)) (.fork (leaf 0x1722dc5a839) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13f677282))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xd85a9248)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ea1d439835) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1da394668ad)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x120890)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da39471865)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x101153) (leaf 0x1ba354668c5)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762bc5582b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0xe45c1380)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 2 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 11 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(prev h 14 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12e82c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x610a212422843084)) (.fork (leaf 0x1e22c456891) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1722844c889) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x11e88c)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023846e8a1)) (.fork (leaf 0x1962ac45883) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722a453889) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xdf5b724c)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1ee1dc39867) (leaf 0x105e04262))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2dc53897) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023c4748d1)) (.fork (leaf 0x1822844f821) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xd159b244)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ee3a473867)) (.fork (leaf 0x16625c49883) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb155b2b4)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1478de))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xea5cd252)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 13 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 9 4 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 16 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x816102826b119110de51884c90f9a1e62215c35f085311f421f4427890227c4516440590921012212c893111e291a204c2d705b2097a10ac21510561016426827287f7185c1b78a3706be106c1f543f38b6223542c7436f8c3a2b2c30b40bd86be28dc1a9836f13aa0f5a05dc0bb017a09ba1efca870ced0f764eb89c7088d0f5e398893111d50f563f487ed04d50f4e51681b714ee06ca10aca33104e085441543cd85aa0b4c12f43cb855a0acc13743c99d763b2a173c2e71a290f061738d12877f0b9c68843ab85ce343a1d2c2e71a1902d605a8c2e874702d461643a1816a30aa1cfc0b518510e7605a8c2685bf0b7c610439b85be307a1ccc2df18390e5e16f8c1a872b0b7c60c42e385c6300a1c3c2e318010df61718bfe86f30b8c5fe437585c62fea1b9c30517450dc61828ba086b30c145cf434f860a2e721a3c2eb17010bde17b8b70868b0bdc5b742fd85fa2d8a186c2fd16c10b965a9830d05ca2d121a1c30d16810cf6513852a848f2894123422f944208ba190c26307d50c6e30e8ab70c350c3e2d5861a861318842cd85fa85ff15e42bd8a4685e31cbc498876685df09f428487f50a090b9e68480011a150b8e5fb828117f10b7e60a8c17022f16dc2dc8a2d022e28da16ecc0514e2301a167cc310baa30ca05acc2305323092059cbcb01662f32005c00b17ba2f2c5e682cf00160c0c1828bdd016a2e4c5d18bb300162f7c5dd8bc4859f29ac5d340b5979a2f2c5c48a611715002e18780b5060a2e941818b9705fe2e1c17b8b7705be0b7417182e705de0b3c0058ec91d8e2c1a005c00b16290b3e1678b2285df0bbc59642e785ce2cea171c2e316950b7616e8b5a85bf0bc45b440b5860a0c0c17582f705fa2edc5dc8ba717462e4c5ca8b8917162e0c5b88b63016a0b9416f8b43168a2cfc59980f5166102d65a98b4d169e02d4184430f97762f22186c30d165e09dc598430d85be2cca184c55b14550c165cc828517350c0e17582ff17090bae181830505d60b9416f8b5516ae2d3c5a18b45167e2ccc0768b30860b0bf45b2430385ee2dca17fc2ff05fa0bc45b342ff85ee2dd217ecb5d00062d7a17bcb6b04fa2db2178c2dd05d62d6216ec2e305ba2d22171c2e705c62ce2173c2ef05ce2caa177c2ef05e23b1c7628b0485e3002c58942ef859e2c82175c2dd05ca2d1a16ec2e305ba2cda171c2e705c62ca2173c2e705d63b147618b0285d7002c58842e7859e2c7a172c2dd05be2cd216ec2e305ba2c9a171c2e305ca3b0c7608b0085cb002c58742e3859e2c7216fc2dd164a0b7c1718ebf1d7a2bf2171c00b16150b7e1678b1885bb0b7416f8ec11d7e2bfa16fc00b16190b7658d82cf944a2c5a005ca21161100260048aaf00150b2e0048aad00150ae60048aab00150ade0048aa900150a860048a9f0015001e0048a8b001500160028a57000d0a660028a55000d0a160028a53000d000e0028a51000d00060008a4f00050a060008a4d000509f60008a4b000509de0008a49000509ce5138a23148509be5128a21148109ae5118a27147d097e5108a25147909760058a1f0011096e0058a1d001109660058a1b0011095e0058a19001109560058a170011094e0058a15001109460058a130011093e505800a849b27cc005424b9182002a11cc8bd001508c63b2800684571d8c00342298ec2001a111c75f000d08563ae8006841f1d6c003420d8eb2001a105c757000d08263aa8006840f1d4c00342058e3a000a100c71b000507a638c800283cb1c5400141df8e26000a0eac70f00150746386800a839f1c2c00541cd8b96001a0e5c5c9000d071e2e38006838b171400341a98b82001a0d3c5bf000d068e2de8006834316ec00341878b1a000a0bac58b000505ce2c4800282d3161c00141638b0a000a0adc583000505662a1800682af150400341558a7e001a0a8c53d000d053e29d8006829314e400341478a6e001a0a2c535000d050e2998006828314c4003413f8a02000a09cc4ff000504be27e8002825313ec001412589f2000a091c4f5000d04862798006823f13c4003411d89de001a08dc4ed000d04662758006820f13a4003410589ce001a081c4e5000d0406271800681ff12ec00140fd8972000a07bc4b7000503d625a800281db12cc00140eb800e12c400240e5800e12bc00240e3800e12b400240e1800e12ac00240df800e12a400240dd800e129c00240db8006129400040d98006128c00040c18006128400040bf8006127c00040b98006127400040ad8006126c00040ab8012126400540a389260022042c429001101f6213800880f70d1c0044079868a002203bc343001101d612b800480e70954002407184a60012037c251000901b6125800480d708240004067840e0002031c2050001016e08f800480ab046c002405181ba0002027c0d90001013603e8004809701e4002404980ee0012023c075000901160398004808701bc002404180d6001201fc04f000100f602680008077012c00040398092000201bc043000900b601f8004805300ec0024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x28ba24bc56b14550df636c8a2e86b31b5451742fd8012125a01ac035099628c2044c37d01122fac5f68be317c22eec51480c317962f445df82fd01222e9a044c35917961c345148bbb177e0bf40448ba68e5f37342c18dce8e4328bc36b8ad30db5024e04a809304bd1c763a7845a8e37318c3148c648e330d5c12f44c184ee1db426e84c0861f1884187471786de068c31282728e2b21744318a468e270fa451c44e189c22d421acc35917a91ace3598e8e8e1f1acc746470d86b22f5a357c6af16f91a5634a8b8c8c0706fc0de8a3104de088430182968e171e5c51847078e6620ba381cd7b056a35f234fccb30d3e32d2380cdcd109e373a038ca31051e01c414846358dfa134c30e41678c6a059c139800504dd1bbe67781f719d91bb66608cc3196632d46538a89193d1b866bd87cf1af91a2e3458a2c8da7299c18c4293852628c2368ca2914c602ba367c6fd0da91b2e2a686d4883725d420d8a368d9304541dc46c794620a5c52c82928d83023c514466d8812112a2a9c41907c112c621d866d04e50f861f48a9707c10ed64258847148d0dc63f587ef08510d1e51681bb03690c16210812b07d907e6263879483ef1c0451781f703f228b43838a2a860714942b342eb8b6a184a171c5a30b6d0b7e180884f14650b761da8a36816b09dc26040b3896228b2058c7f50fe209aa005c2dd0d8202d416f82f718260b8c1b8834700160bac181830517e62f845fa8bbb01622f845bc809f145102c65c08b9501662e9c5f18be117122e2c0588553145502ce5d18b9117422ed45e280b317b10d1e1a38baf17762f0a1b8cbbb06e22f145ed800b17e91b061678c3c85bb313c62686c105ba30fa360c2f7181e0e6c1d18387859e30ea17bc3870d820d645ed82f706e22f1a360cbf106b22f545e58bcd17de2f8c5368be086b30bdc5dd8bc285fb0b945d542f785ca0d1c5d842e586b21b0436382f705fa138417246c78d5e2dfa360c695171d13865a684e1169d1afe67d800719f91af669a80051a6d1ae66a186b91a8609b46a246b994621dbc6a243418d7228ac6fe83411bfd1ae66fe88b91bfd1ade72f89631cc11ace745845f1d111ac675582cb1d590dce75980091d690dc61a38bb506e61a541818b92868f0dc435886af068d1ac634a8b908d5f2de4514806116f51ab669387511a511a760d68a2c8d2b2e240348b8a8d1b35d46c48d8b1af635f46b78a9b1acd1a1e139828504dd19c6398882e8cdf16ac30c4207841a081c473466d8e5a1e72332c89d1136291a132c00104ca199232fc7d10cbd199610d82108cbf1f5c13942c7858e1f3c51846598c2e068c09182728caf23b457188ee82af28ac0a381570ad119364128a328347184c0d186168c7f0b2415f826e8b5f1c142d786128c7b28b408685c0836f06dc51643219472105c190461194561534306c6fd0acd180e51881bb037a070413782bb0c0629120b6c16b02da097a305c3f107fa29120f8ca4503e206ec0d946098e9e210a303ca39080204b41f14605822606b2301ca3107e20af414b45f1810e28aa2f5c36d06d6097a2e5ca330e6622443f989c10b851726519882b15c620b22e3ca2b0ad6050c2b345c587960a422e1c827146514c64218531107117060de81b48b7f06b40d980550b7b06fc13745bb83c207b436b45b99c8624d4722424b90c2219413941d583aa092c52345b7832a296c0cc458d94720fa454c83e28b1718fc31e8a4688ff202c23f45898ee209aa2c3c4fd1251161651786fb0ca61b6a2c1c85b10ae09ca2c0c59d11e515fe3548a468af731a463f45799966070c65a4563956a15c22b0c9e31006157e3a5855d90862af441e455b945e174436f455994720d7c20b85368aaf20bc519448b86a6122a2aac74f12e6124a2a3ca3906be150e20c85368a83210c55f88408a7f248c57389268a7b175c29dc5970b1d14e651c83e115420f9229bc3e1147114d673982b71ce914ce2cb826a8a63051c24c44ef8e9e278c277452d84e61cb44174527915a1182034c0690a4e28aa295cd9f1b6914a670482a11c15140674a85008a230d7c21f450f953a111a286c6951459140e1a98440896b12d474f4501896a3a7227fc92f125a291a27ec9df13b2291a27dc449150610fa27cc925146d13d650089df0e062842279ca3712422bec49244b993c612e2278c59d04e513be254883889db11740b7844489d71d0442044e98c8a163a273c45d0889139623e848a895f27b425744e38c46189c52344bf9c860f1c72244bd92f20f8225dc7c3156e1f0225cc74f107112de518879515d61e4a25ace9905723a6a258c705096112ce32e865b04d512c64f284af8b6a1a2a254c805095112b636c8add0dbd11be51687fd08de279c2388691034e09ca255c5af04d512a6401826a894f184c5678614894b1f243e58a468947055c13944a18bea2b3c2f9449f93b62784523449d8e8e1ee2245c16f0915126e4208af510751266118827289271eec57587b8891b1ccc4e088e8842b0854519448b88b2111a244c6fd0db111fe404826a80d301a42948a2c88ef09cc21d87410f8111c641c820b107d11be51689e70d1511b608a83b088d728b408581b688cf16c430944638e9620e2230c84115d220fa22dc9e30fd620e21f9c5cf07e5114e3de8ae70f81110e46988d504d510ee3e687c704e5) (ReplayFast.packedGroup 6 0x22061f18a7b07d51c661aa871890fb07bc0fe8a4490e31bd437284ac90d711740be844480af28cc22e805705e521a637d8a2c90cf060c431c18104bd218622c817b08812176087874c86cf0da41b3825e90b7017c17945718a8a15c2199c333113e28ca42bc27904f6097a42ac8cd119e09aa428c4a50d4210ea41bc8cd0fbb1d1c3b343318fba22541988a328fbb22645184201912a22445188a29080200cc14841e583ca08043ae47d1946622442e147cf945e174437386d88f6728bc2ee855106b11ebe1fb8a3906960c823d5ce251c6d0efe70c8df5077d1e8e6e88de28a5f14bc6e1479d9b5236f23cdcd811b2d1e661a78d6a8f2f355c6b546bf9aae35c235cc6bf0d711e5665c8ccc8ddf32e466946bd872a328a35bcc8d19451ac66468ca8859f0b3c63f42bf857e316a356cc4318b51a1e15f8c548c5f310c62a45998a7a1f3c6e9453d8a5e1ecc6df452f8a5e1ebc6d5452f874a1eac6cc43a587321bbc6c14399869e1af46b6434f8a5e0d3c1cc83a51a3d14be3568d58869f14bc1a787a319c914be274879d199d13a61ce879b19750e761ca879919490e561ca8797191d0e561678795190107c65418455145a11440f842cf85920e7463542c9857e0e5462b42bf86ea0b3c622416785921f543ef82bf0d0d0596317816502cd124651785dd0dfa152436a448f8bb6232414085b10b3213a2243c281119e196c29e43db941214ba11bc487046d0d0e24883da846b123c11a42e585ca2f441a186b717d10dd617283750d622f4a359c7d10d6514d629a87dc906b1f443ee482f9c823942416ce3f1ca120ae7208e4e905338fc72748279c3e38c2412ce1f1c5d208e6f684e09043372c6ee481f9b92377240ecd9f1b6d20666d08db4902b35dc6c648139af23632406cd791b1d202e1d58d6285cf3364173480599b60b9a3fcccb119891fde6578cc48fcb32c466343a3990e3262005c00b18ed0e6e0058c7485cb0e6c1728bac87372ea45e043739d420dca1c3cea11d4d02260448c5e868b022462e400b8112002c63042f7868a311a044c7e5070e0e8c1cd808905ee30423f2c34518951f861a28c4886e73a941b944b59d2e12d2359ce870d651f7674286b28e1f3a0c38747d99d021c3a29ace5d0a691f4672d85348d5f396435746959cae1aba294ce550d2913866fd84e0878337e41e043419bee14a41a08e028a5314a470747cf9b761ece6d387af9b2a1eae6bf86ef9ad21af63568d54875734941d543a19a460e821cfcd21073d1ae668e83988d5b0e9435c86bd1a361ab469546bd8d7a34e235cc6b91a8d0b9e67582e6872f33a41cb437999ce0de235fcce3069d0e963d183a50d7e33843778cf08d7f1afc67f47a399961e7665b879b99421e66645879798fa1e56633839d98a60e561678c4086eb2f9c1a142cf8d6e0b3c1ce839518122f941ba42cf859e30d235bcbcf0d632ea45de430d967e0c321e4cb3d06190dce1e483730d623ac21b9c3731d710f261e486b70d623aba35bc3731d6d14d629a8e710d6e399a29ac5351cf51abe3578e6f0d6e3992357c5351cf11a5634a8e6d0d6e398a34ac5351ced138627083411c0d13862948e1287830f041a08e04878314a470843bf877e0d0470043bf8a5238321d5c3ab077e1ab469943bf8d7a35021d5c6b91a9d0e861d083ab0d5a34c21d5c6bd1a7d0e8635c8d4c873f0e7c1d086ad1a5d0e8635e8d3c873f1ae46a5439987320e7c3568d2c873f1af469d43998d723522173c2e707321bbc67c43998d7e341a1cbc3c1072e1bbc67b43978d7e34121bcc3bf06f21bbc67a43798d7e340a1a7c3ab069e1bbc679434f8d7e34021a2c345074202246068398868b0b3c61c434386860e7c1cb837918150d0e1678c36861b0d3c34a86af068a0c341a184e08f2700d4514436586ca28dc465478d9cd2106c73547839be60ca46f8448188fa12043048a368b7f16fc51640e7850204cc08780e68e3f00043ba87490e3d141613e85070a0919be310866e8ef728bc37e86ca86a30a041a880f101cd17065178a050d9514ee140853a821728b408585c08e2322cc2f844f593c628dc4f389e908da28b2004c00909e906b651683a9075a06b2178c00505e10fce14083f287c30f8451c42ef8a9e191c17744ad895a28ba03fc28500fd0ec61d88a368d271a4c516468f8d1e28b2348c6911459001e003871085e70bcc519476780021c7a15bc2b713051d964908a368ec724a451b4761924628da15cc2b913f11d7e00287668ebb247c51b4495924e28da165c2cb09291b6e36d8a2e8daf1b5c517475b905a28ca3acc82914650cf6034833c842300041084757905628ca27bc00309ed0a8615088c28eab1e7451847538f3628c23a6c28101cd0bd617a8a3285f30be4519434985420d222e6c2990b9902be0578a28851f0a3c518428d851a28c21d9c3b3146d0eee1dd8a3687730ee451b43b7876e28da1f4c3e914710f8e1f18a3887cf0f9c51c43e587ca28e22c7c2810b1d06c60d88a2c836706cc51641af835e28b2101c007040506d60da8a2c852f0a5c5184295852a28c2148c29114610fae1f58a388e771e4c51847358f2a28c2386c2cb14191b7e3cc8a308dbb002450846d98dba28ba0eec1dd145d15b62b68a2a8ae309f4282456f8ae228aa2b3c567145515ae2b78a2a8ad315a451544cb8dbe))) (q (ReplayFast.packedGroup 6 0xafa044c78d01110e663c689cd061a0e623ccc30d0f1a27343cc46bd8f1a0c3435e439d8f1a0c341ce453d861a27343c6853c874b0c343c689cd074a365a343c30d0f1a1a1a582c30d0f1a13a466642cf8f1a0c3416742c98f1a0c3416443758f1a0c341ba42e58f1a0c3417243958f1a0c341ca8ca88747002c1d1452f8f1a2734186852e906b0f2441a4535879214d2357c3c90d5d1a561e48694904f281c4134825940e20921e0c783078113863c18def09c12c0e5038e1a9603281c70e4483810e28a219fc483082a0cfc0ff82fc95ff044c3a646cf8d9e28ba57ec11503692bee1a58a36827b04ec09e825e95eb15e466041e58c9e194437c8a370b6a0794135890101fe0baa4bac9750a6d2bce3a48a0e95e31d6456f875695d717f456385f682cf35ec0b38d7c95cf28e421081370a6d2b8e518802b117d2b8626f89730f712b6e0fb86f9145a05bc1e94ad99966075c65a4245848a210a56aca31056600bc14a4ad3912a231429f46d58b4616840cd40cb819603243054585945e194c51785850df62b4436a4acf8dfa1872562c8c5112a23ba39ec2730e7a14c255bc85514ea09aa0eeca2f026a07cc0ee4ab59c9639342dc8e351c712abe3988272955b390c5388e4495570c343c682c90e3615ea552c3e3154a0f92554c29105630abc1588a4495431ddc54fc8a911192a7602f80610b852a6626684c301692a5602c81bf03352a4e517837d0db215242594a918e0635bc6a88d5a947b1bec3288a3c95171da43b6826a950f24d41e88a3694f7017c5144a7593820e6e39488e880171e341cd8a7b18a2282453a800a94f70d140054a0982ba30fa503ca391c2a0d9470b478d980a168c60343c98f1a28e2186c30d0f260f224e6c9cd141228c23c1ca290f06281c5184a7585ee02224a2c9451465152e2a584d911b129ce20b83b094e325544a9827281872f8c0618be0841b083424a4a6f93ce27c42244a6d8452082442140f581ea03b42b34a6b8ada040c2b34a638e9e24aa530c95f0b42128252ec2410421185631085ab0c290836106875c8aeb113422545738aea15cc52349e9948227a252dc3f907c5296631085a9063512c6518843b096127d64fa87548f7b106c3de4a5793c6289a36fca310f9a1b7a52ac47d0895166e310859b06122ac42fe4a5387de2912528c2691461293e3108272949b20e44df8843028e09ca525c6230c2d29264f38a438a4a20e2520c149028215a251fccb30d4e32d251ec51f0d150b965dd82e4870b0e141dc4a3b9ab635ba31dcc630c76319251ace4312aa39120aecc6302ba31924ffc9ff14590a861508a46944f10142ae84610e8a146c1394a259072288e290826a943f16ac24a81cb0c350b7651b82dd15260ee250ec84d0a3620fa39cce271c7108ce5198739144208ca082c2eb0b6a041250dcc891921143651685a90c36071c2864a19945a16a43498a17838e186a50ac45908951aae65986ab1969092e6e6824b1b9d284e067826e834f1a440d3868a9423155c0a885c2941f1c943b34a0d848620e2505c06500fd259e3de8ae50f7d1b7e51884c912ce1b7a504cd170e6e3462503cdf1066637ca4ffc51d107e056434849f99086051c41c49f78e6623ca2c8c5910b1d0416082861a896309cc258872d13eb2ac43a949f389be28aa4f4c1570ead276e310861d0c2a175425e40cd97c62f8406680d304dd27662c7826a93af37146ec49d3947209d449e49cd9a2e089c68c49c984fa097a4e2c41707d5090e1218210937f1d0442182290f8526e64d889b7880a20fa4dac43b04e61d043e149b1957e14744c049af8bea046c2fd49ad92be10da4d5cac50bed26a671589a79c76392a4cfc33b0da50b7e16f826e932f20d434a84b50fb20e1c28083728d371a6c13949938b9e174c13548819922329a385c88114711b7e3858adf0dbd263651c84191281262626f8554930b051c28e84811459128e5158525107e11c4251856c9307131c135497f945622cc4bf4981880a09cc3a0884292ff28ac29284df0acd071647481c511e1131626280b4839b07340d4869292fb15bc55e849692f71cd408e87548a5b28cc10a84050a1614b24a2c40504e61cb43ad458d94720fe42c6494388ba110249ec93d1471250651c81350a6d24fe2698617023e125a49ec135084214da49dca2d0b6a14944f6868a926f045c3ae49298b42258c47749278dce156a492c08b011a097a113c739044e28ca395c72b0e3d248e518840100660a3a490c1b114ea06ca48fc26b120202d248cc1830302215a48ac59f12aa239a2a1c12b0a85214620d84170f711a9639888e681af10ec352885081ab035c06a8a448db70d6456886da921f05f40bd8856920317742ed826a91fb177c1f148fb825a097a47aca4709fe256447648e192da189c30b48df8b8e125c09088948a7f14fc51b45ed8bda17a432b46598f721ef4104865891b717642eb826a91b3131c05a48d784be05b446048d583ee01a42b348d181de232e088874c9187022c51448c181de049c3a648bf85222a3c14a48bd828a05542b6453b8bae14ea45cca330e661f42458c27308761d0c3e1422391de088c47448a7918e232413548a58e4e1d9a258c4b11461228e1fb88809143143456686909113231c444489984be05b40734895926224cc13945138a261412444c7290e3d) (q (ReplayFast.packedGroup 6 0x2c8a5d2c84d028221024bfc97f0e0a28aa40dc4550595205e40d881711cd2e8e3bb84dd0f712e8640d881711d1100e201896114612c1e51b875d15ee1d92493c643145e1be45838ac3124d2e7e26b87df0f752e7600b801108112e6e4268141107d1a5e38285b50d2d2e664e08b0a956328e44e28a790ab117f62fe8ab10bf52e5e50e8980972b1b943758a469727135c312861696470f3c5914b91882e0ef25c7c405160614742304b8d8a42159a5c5c4d9155129ce5398a36965f281459041c1946e045459741bb838206ec5224b89945a06f40868a5e8847108c51b40a7814e029414a4423884611b2579ccdf03da3372044caf3011229fc62c4089811231c253fcc6318ca29fc6284b878b421ccc5c2c8e717072bdc47445778aee15f41394b8182d60d8c57f4b7f80be079c0c98b7d950206425bdc5251679192e2928a6a847b08f410845118c8619243258a2d08fa0b34288446d946e11f423644c58ee613125bcc3cd128527161af89c480ff15142a4826a80bb20e4576883a809322d44548318808b09bc2de805d00830114024804100fd1d5e3ab88bf06530ca45184b6389be2aa2231c80308c52c5e310859d0bf52c0e20282730e8a210a192c32514892c060478a2e95f70c7c18c4aa98e0a0baa544c9c1112a2b14592859d155d253604b8a2e8ff31bec1ac47e58ff21f946598cb51956327c5448c9c904f22443f9888c849b23a412688ec8d4b117c4e08b3e8bc7189c31185e30c421094139894d0d492096518860b155113862708826873f1384412437986f20e7a1a2c34518e12bce0448c72904f2c044134ad3960238b21d5c3411ba2379a1d0c3a1139a0eac6b24a97874235824f8c3a11abd0d061a08b02878337ac1e0409b8132026a242c9f1090a28b20f6c1ed14511cfe00a8b628e471cfc39140bb804202ea50fcad3146d216e50f8a3688d328cc234885a8ba7100454b454b8ba6152a4bcca3912f225cc57d83ea95e31da4579472b918e1caa2a1c543147124a61fb8928947b249c5174837900620da510c6470a1215c2468c12711a121c64388a2e914728e413488a28d9328dc23e86c8905f1f5431f87df105d20264048b168983131c26048cb86c6232a45fcaf114651b6e51e8a2c8b2b1b6c517458f8c8a16542eb858e911322fc51847f18fe222223d7c7af147108be113822e845b089c510822c8d5b1f843564b779382088a03ec07d14891826108825e87a706cc1e98a3713de18225bac5eb08812dce2f5821096e31d3c51b4b6f86be28da5b6c73314612dae1fb83e296d337a41e04b6789be184a5b2c7ed0a4211825b1c36714b92d8626e86588137026c12f4b5f841a09ca5aec6250c310d762d2859086b70d6c1ae825e8123024451447838f0620925adc5b9146d2d6616182c714890c1e1838701146501060208043032d2d5e6ea8b55960637941a04921914e195a026c94b1c89012e4908a2c809301240268196808b01140258196949f18945274b538ca2193c1354b4980d214945a443079b9a0c1c6e74b518df628aa5a7ca710cad0b1e6bd82c71af91c8e45387230ecd0b0e6be8d7b05862a6e3708a308f4735ec54d8d7c877f1e8c1df45898ee616223b7ca2b115e159a347c69115921a3a136c26d0ede28c2023c193008e06625a6ca2d193a1a7c5a5cca719790dd65148bbb06e926a658089a8941722b452440bb8176282a2dec1bd0b792d2603f81bf14592d1e166845d08952d161d8806f07712d0e0468a28968316744744b3f88fa05bc2234b3d945a29ac0d384a2895f12bc5164b3b8ff61ffc135454f945e281413584b30a9e0d62529c3f514a51bb666186ed193a329a51fca3f0d5609ca260c5d30981052e077814a967307b40f08489891228ba546ca3105262a341484b0988862c2259bca3107ee1712301c60307ee28c2016c02d006e02ba59acb011c552576374895d0e19172e02f85ca926f24dc3a64b3394e2225451b8b3182260b72597ca3708320ec2596ca3708320ee21e7c3cf126a28da2a8c5510a9e09aa595c05f00c21f42465c13311952ca62d188e6964f22a441c47378ca6279c4d94227844e1cdc5184acb8df61a2a301c60314611d8651b876315961d82592c9c1118a23aa2ddc8db0b7501860308a28964729c4001826e8c0722fc0178602958f19244e389b291d723ac56388f09643194c4f289b28b8b28c413185c4963f1d2c3b34b17919a2c5a52fca2d036a297c0d84b1d81de2c6e0f38192963328c41978922962f1dc44524b15945e19243738720962707b40c94b1191521822587c5d109112c1e5838a2e961b148c4804b0b918a2c264f189b2960f1be43e74a4b9ace36146c386e11aa61e5a114c75512f608a413946f78dee292a02dc19300b6065a55ac4df092d2a5e2d089630be9140e22b850290d72a5c1b6886b0bd52a5e22e8447089205ec1e6486b879a21aa1bac2e506ea030c5e54a0788b2295246cc5490bb2136c46c428d94620a3454b8294932f117417944898a9a1222417c29904e50f261e48e3d105e2ad44cb48238792265a359c3c90d651e0e3c18822877f281c3c183be8a530f2429443418f060d023f0c78d0fc11ae64e686b8869f1e344e6830d069e35c21cfc9cd073d13a63c6830d09d2334a1d0c9cd0741202e4e6880a868b1e341a242f78f1a0bda15fc30d0f1a) (ReplayFast.packedGroup 6 0x31ce3a287310ebd30266c38c0893d331c465e4873979a0b9228acbe317c2145406647f993d221cc2e340c780fe1fe2062cbe1018a031a638c69f193d31a663486b898db00142bb4931946e24c43a1876281e3049c07846cb8df61b2a635cad31c7531a6387879498cf35ec6be87df1031292e3a48ae08f4730243d18a4a96a331840438b5098c30244047835898bf2d342bc8cbc868f28b40f7834698bb33541cb4c5b9c860f3c722436786ce2cfa0c3cb89030d315e6368c0498ab03bc57f416582ca3192629cd851811145614c85768a0b145428242bb857606ea627c17b02fa097a540ccd113e20de416841af950206ba626c57b1925312e37e8b668e1f15ec35b45018e1e14023cdc7970b321e6a5fccbf9036131266e08c479b0a30246d64c0f9382303a4d3c105134d2ff60e98005147d2d366498c9d169a329c5fe4c459b822d5a621ccd106f12d7e2bd8c93194d031e0638a44863b28c4130831d05620a524d3c85b16bd208e4148b35134e208a620c405136a09cc21d8ae50e5a1d7a61ec6f914b130ee39989c1142118f6721863d1c89284e310859d0bf1206e03f826b09b602d2267c2030192284a078c18101e1118628d8460866b07ac19a881a898b133c2624c3980fe0caa510c26b06fb1484510432b8dfa1b3c56b837c85970cac1654c3788ea11442234c358f2e1e6a619c725163d30c62e38272985f0374202851b0a4d30b642688be98570b342814c298dfe1b72613c53d0e020efa612c117036d308e079874c9843000c2de4b9791662e5a60fc8b5115a1b4a38bc30f04e6134c38b47d58e861f543dd4c1d8e8a157260dc097145d306622f8446982f10144204c158fce26e23eec7290fb9304e0bd8af297331fac5cc4c11916e1b72084ca11087503a608480e8981f1ccc2e14be58e622f92606c7290e921d9a5c0c0ef1701302e394883697e3159451341d39966074c65a4ba7915a223229fca37112a1d8c29f87430b5a09ca579c0ef0e99040e081811f0c2d250e16689428aeb11d42ba48198faa09ca3ecc10504e51bb63a788b3052714944f6805c80fb1f64280407b851e0a4c03d807c889b113423a844685a30b443768818861b0b445f88ba706190f2637683c895572fc45d38aaa90471bb4411479b85a21e6a1a7cbf1174e2bcc1a744e9974e2fc4274481d85a22072295c2d10a550afe5d382be8f332e9c5f887988d7b2e9c5f886bc873b2e9c5f8839c8a7b0b445f88ba715e614f2343cba70d0d2c165d38bf116090b3e5d38bf1059d0b265d382c885cb2e9c172457b97e215ea1cacbf1174e0e521d1cbf10745002e5f8800b190e326a297c2d117e22e9c579852e896b1bb425a45018dda1402604c2d11b35301e5f88c84980b2fc46414c0385a236722b1c5630ad9300645984db0f712ba63a7876288931124542844094d327bc02e492394d20c6234dca370b5624cc57446998d321a6a1d2ca31064e248a1cccbf105a22e9c1cc879b17e60e9246ac5791939076e0ed816f10d20d6231ec3cf050a29c20c3ca2d021a28b40de863d11aa06c20b1c163030e23a25ffcbc114792ff665f8c890d6d218e4318bfb9382017c51946ef8dde0de25fcc1170c252fde01a80ae807b171c01e4bf58e662efa074c0e90e992fce3d18d668ddb1bb451b8e9113de3a4a376ce91090a3a4a168cd9105a236443f78d9285a328cc1688d9283af32b437641d383ae074c13740f181e221725f8cc7902e231ea57aca3908021c2a32aca2d193e32ac57a417988ae0b34220417182f228bc32a817114592fbe45a86d295472a8c21f4be7946e1d143b08be697db1bf45494031806217125f5cb351c752fa63ba877704d52f9e07280e111291096212855697cb24c447848fb826223ea5efc7950d712cde518826f005e2cda115c93111d50826104822b0ec1072665981c919692f76644857919222d2a105c20b04621d825edc1e715292f665d38a2b179a030c1644bd788060f925eaca3906a6228a5e9c26b16761d9a19ec55d067a20f25e8c0f301cd0dd61ba8ba781222e9a5d5cc93194e2eaa5e7c4df11661f125e4c8af0f892f1e4f88d72978b1bfc523450388ae0d4c2818a8508912f0e37f89710db92a8e551844497831914323826a977f28cc4488556977b09f4135454b8ee6152a5dcc40107c92ede030805f0eb12ba627c8ae909292ed6099813708112736098812d081124ee2ce8656905f28b4382893a864b0d7c59f431d863a0c92390ca2f0c921c823c6cd7b0c7e35f2350c379197a33422cccd7b105e35f21a8c6a10b990d060898350861b2bcc1a0878d139a0c342cc8de686f32bcc1bc46b995e61ae21cbcaf3072d2016579880485cf2bcc173439995e60e623cccaf30f310e9657983a48f7b105c3de4bb3811e28a201ec8af0cb100ee01d803d0d392a1e08a83bc935309d421085389033356c6ba868d101a367440c8db1103e37143c18dd910522da44d4882294373304376869f1435218e22f89c303250f3e1e78a8704dd0d961b28a38807f1124223803f10c52d7626b8b5c9763109c23e8764974327b4291805c957f16ac315861a94cb28bc53281dc902f205c57b8ba08a1b28b42868abf14312d863bb8b608c83318c3208c64975f1d044248540975b137c37e81a28fbf35ec3ef8d7c975715e465e4ba988060fdc4734b23950e)))) (q (q (ReplayFast.packedGroup 6 0x16da0cec15f146209d43f582270842021c515819d1382085c035836d1249085e49e853707d604cc5da85d507e20ff420186d30122249445a8339066e21c403184f5042e267456e8a0113f623ac47485a107de168c0b781bb08460b8c4968451076a29145db838a842f13d44e0808714561fac1138585145a108c59288c5126623a456385a3042d0fbe51685250df62cf21c5c1e30335085e516816f1382021c51587eb0da622d404889250002018c109842309ea2c2c2748a27099a000c26185bd0b6e10b4025806914d615ac0fb86b5023e042c2fb8bdb04dd06761a98a8f07da04cc10d892482c3257c4e08891140a2c2c32e865b0b121cd461984c709d1057e0af8161140a1534456876b104d05860438a2a82bf09d4210815f08722ed429b415f84ea1fac36988b5067628ac676815f00d60db4492415f99ca262c4fd8a01132a26740b782750da60cec5158337067222d43f58227084214dc1f58ae7025604cc143896102c205bc22c857507ea0fbc1c58a53037621f40f1819d00a6016412f821702bd0586475816108fa045452a8b4708aa29cc08a8a1d044e24d42c089031722000c22d8a4900da01a46744161811e108413a83eb0676258424685970fd628ac45a8a1d044e14dc2ea8a37198a16040b08ce699db28b44f386530a4a1bec0488b3c99d70d4c1f5416196ca151443883b482bf027c101815f02c209ba672c16f04ea1b4c45a87eb08423394676847d022a29545a38a1508be11544af88d90a860a1c6758a7299db09d43698ce506761fac51588b5146e278c50e8227138223145cc895f0cba196c673858094e71b245398b45010a018c1178407046e1032675c115044e278c5928b0b126a240c49986531722116c298806d00d2000c674c5bd0095339e13a842107d60a1c54586de8b032c0c44a858099cb01ac1b6892499c7234c5784cbd8dae2b0436c4acd997a0e5a27cc763159a13e20adc15b11d10a7e51689ed053d317e4f88c5e994b0dd465240f594561bec07a48a1914228b2378c6f10d25106e20d8a3899c328a45dd8bd899bf362440e469f97be1a7c52e4cdd8dc2354a652c6ad18ad2db65b687348f3f1ccc3cf49f3910a220c1ac41cd945a28dc2da81050d160734349476f9ace1b8461a41cd828a07320b2c6ab15b205922f1c3271245125606e824a84e3101431983b4841b09c42f141cd892a08340e6827286ab09e41aa83e28dd327cc3b7446593f61ba436c42cb88ca0b2a572c83f15ca20f2597c443165d271e0b88649087d259e21d8ca4868306041a047cd88be271c22445af9456137c4598cd312fe16bc03f47538f9a259c080875299b739fc2248459104533660b78b46818b03145f149899166262266bc9d514812b863a788b315c131c63778c7106f1335626f85c699a71bf42ed890100fe2e32616c8fb07c529062858c2c82af055c52088be99a3284411485568a0f213428388be999f0244666c08712fd332e6ea83c0998f026c5174cc592ae24b44784cc384d22bd201eca2b0dfa22bc01e4c758dfa31d265dc5ab080932e60cf819c996f2a5c6b94cb19bae0f02657c0810bd532a62048448994b135c3df49b5887626d426b896699471be42ee84d905d5276648089d889cf278c21384e69943225445384949867231c6194b81825a2e0264cc901193209aa64dc1810855060e0c1842a9933137437c82ea991f1ca458f43a5946209a41d246998c861a6433b4ae988be27042204387946e278c5744373870e0dca646ca370b6a303a645ca2f0c861be42654c87940a1ddc3ba84e8990b040c139462d97c615dc5f0462b8c5618b452340f59456149445980f51035320e4a18aa709cd3206553844098df0b943174c5f9ae631566c48c068c1310243044c3b859a0c7c4914c39881210a2273c2cd09cd03565f180d517c1300e2478c02981f28dc4f6874f160d1ac66448c910d62317a601c7f10aa12cfe6e38dd895730d3422c8b3e94bb32241ce8bdf11aa2c12405c45d167d1d6e55c875a8583213442042bb83760b0415d45bf804201942df416582ca318a402ce43164639122f3c4d30c2d178e16b8a5c8237179c08d85e283b702440b881da8e4702fc06c8722874320141d042e785ce0e8225ac2e710150e1e25a8386903b300c40e4c0d980636ca603cc031b610d161a28c0681130224603439799ae0e5a602cc6f18090fee20183fa818f031c5174b4d987228ba4f4c16b18a927166078a328d971b2c517432b865628ba4d4c8c71819249e61d8a328fbb1fa43ee48d9938a28e239fc9a914711986008873e8177007c05d45cf82e219821aec5cf06b91db64938a2e8b671db446c453b8c9e23242d9853a848f1d4412346bd93d22d3235cc6bd0d712a7e4488a9e98ff28b432885230df212ba63ec6f3157d2dfe22e8b7e853f16cc565429b85360a7c3694c6d97c62f8463680cc959728b42928aca81e305bc0788c7698f711642204c29884e01725d5c6fb14d52c1658286b881e30b6407840438d3a010c0da435b93d630a2078c40906b603c240cc81918e527a64f48baa85770aec2de4c73880a2254639827289d312cc5cc437989d20de263cc8950ec531de22c835b088103f607e826a904738cc51b8e210b72208a608c24300b91c263848c10985f15ec358479581c630ba35ec6bd0af21e5263ac4d90c25) (q (ReplayFast.packedGroup 6 0xe243ca8639062224940008243038e2ed413a806b02662494108823b04860fc419384490146117c46b8a3703da1b9427d816f08a2109c23d855d099e211c42780ab055e0d2427f809f0142034436a831d0e662ea20e3c1c7153226bc2cb826b09f6148461441c7838e109c27d41c78aba289c423859d0bf618dc0e344cf889213ec0b784510376109c522887d03c6090c108823b00ba01a429284cf036d18e622f8a310e6625ec22e889515ce33422b6ca2b02562b0c50189fd140a28b437d85250ada29ac27d8427107e2cf4251884b0d7616742fd863903a9267e20183ea854b28a4152836b06da2492152c06b04ea108429b8bb50da6267c1528210933f09d4210853702662492305c405183a09ca0d2c9d5034911ae5168b531595080e11f826e829b149451640cf89f6109c13a808b0da60ce419b833508420fac29b838b07e204cc108823b11a201a42928a2d02de30dc0dd860b10fa06dc23581e3029a080c06780cb04dd24ee14f807e91af19840c1819c89e322544778be509e1133e235814d099d0ac6158860b052d234636988b51822249245ec95f0b4212320d2c95f170d06562de8194808316f4020826e8333067c0d28198904b05ac5e8456b8ad62b042b4416d84be05b45e847f592be165c467848c81a316f406881ba8f6f28dc08a8b2c8ee706f43b946418c761904581446380d2118a3b9c1bf166d1a5644e86948eb71534456875a846f211c20284c9046d1d6e2c4882684672d546248dd482bf057c119470d8b66338c25945f796fa2c4a03ac07500da17da34ac9fb137a1c320fcca310ee607e2326ca450376078c0cb45f7946e04541db458b97062ea215cc59113aa16845c241cb8c922e620e3c9af0bf62c0c0e581c70c720ed415c8a468b03175429c44cd88060faa211c52d080a1d6a206c3d51441067609b819c86f727d45184305945a07ec57e42d182f62342124ce530d2908de2c585f680d701ac514404d809a390a035c06b010e28aa11ac275133d01ae0358a28845f167449988ec842f08bc0afc235049101ae13a806b06a6057c16c82d70715057e035845906a6085c13a815f09f61b4c2248441084e22d419d8a2d02e21bec29281a70d22017411b829f0e8a1d2c1684237884209d41a986d3145a22d4292805d0ea22b2c08b83b706f60faa035c237146e0d7c13a806b05b20b5c1c5406b846e28dc1af821704ea01ac292815f09f61b4c21388b50676017404887b714a50b4603f8a6b045908de376806a845b22f413941ef8a4a29ac4f68a1d094622542ce88e708be2ba42248171167902962928a6b13da287449d406b814a01ac1b68924814b0294518895f145a05bc13a815f08420b84116827503de0b6416b838a845b28dc21186c9064a10ac08a806308aa0b645da822d07da08dc042840d080e023446b404180b201020f7c5b902be28b40b7821705c2368c0528a3112be35440478cc90af2327c71082750e0236e46f08e7f08421b4c2158ae9067638cc5c38bcb19120b941d187e10fee022425a8c951956330462e89f1023f394c29b82d102561fd462140a5823e1bf4052411f80d60db449240a584ea029416c82d707150296210821704ea16440438bcb05ca1f840448305187e29cc64b8655193e28b42bc800b0fee023c6648c5d0742057c0b782e11b4630dc0468327066a1c046dc8de11cfe089c27d86d308562ba4213847b116a0cdc51b8e330122022c41288eb099a23a457687e90fda168c2cb826b11b6226410985810b42168c51680ff01ee159c2e3849700d2225408f80030bee16f40f686d5152a0184052826f03de19322c0ca99112a136c2e344cd943a024451682270b0223a40018a6b0b4616842cb80690a422264000821304d6236c2de8a9901ee133424b811f0bee07b436a8a95014a2a740f7826e904b16e4710822715ee394c1f58ba9050e16846a98bdd150107be3be846b03de209210bc21700d60db4492493b912a24ec25148f58b2e2fa210bc54d115a085c292827502be108429b8bb509f6021c2138a530f6e017210bca2d02de057c046821708b22f446544217945a09d40af816f05c222b43f3854d044e108447a888710ea14dc1f58133176a175420184fb042e2ba421387950b86155c40b85970b3a2c0c54c87f10e9e289247aca2d02de057c5c886fd11e92e4651b831508552bbe290883891eb1084113815f04ea28b4047854d0b2a20462a6874f0fe21f9c3ca816f115a14dc1f58bb50baa100c27d8ae902c6109c24088390a4209ac5f48aa11532225440847f597ba30fc53940b194622bbc3fa80b10b1207e2126c6e5049a23d25a5c12b17712d2641c855d109e2d22170c2ed05c2110257eca2d08fa045434e481190221014573c59d11cd2b76516847d15f92b1e3738bc10dad21a60b8816f10d21652547cc911696310a182c40106090cd61fe833494e71ab438d8c5694a71bec181473588862c7a2d3c13302f60444611459192c60faa07cc1bd01f115d62d3859087df175429b438b88422b9c0ce853682bf057c514419d8266097a0afc15f00d60db4492415f833a281413a8421127a14dc0998087145615342c2821704ea057c5188421033a22a429b8087145628142a685d502662f543f58227164a278c4998925000213a43a78c87153214c210bca2d0846018c49240f981f2) (ReplayFast.packedGroup 6 0x28bc480877a8d1b1bcc37f83b4884b0ed421246618ed6209a31ccc910caa32b450d459b822e16d434e4395946e25cc6464329913e0ca21b1c3750fc2316462b8c93072a1af4132436186c60d844924355947204ac1fc83548b0317442cd457b88b20d342204533828e20f2293c6f5095913d671988ff1c69051e0a08147117d116e51c841906be1c4a209c41307c90fd654587dc87df28e41b0854287170e746384379993e2c12063c8b30a362112029c053018d025604a825e82db1c640b643498d46035a196ca39069610641f442e39aa21dba165c35f14710ae61968a28855f1d2445242a58e9e29a214ecbbb145228ac5e680c314b909961ba87e118b2315c317857b0d6232241ce837911aa1bba121c091011e12b211dc4c915d508de0d389b6841b28c44af8b6c80d709d403541ef8ed62a7a0f5c5b304d5072e07c804083770fd40f582ca818f03ec58d406b80d628a2052c0f30b6d027e3a38b5280d7029439f806b14622f54052406b976a027c05280c700d606ec0e541db8fce2e9a0e5c087145506ee22c817106a6110432d865d0eb501ae09980a506a601ac5da86d3037628c41fb892504ca0a7436341bb976a031c052835302e211642208653145a08d451589a514aa1c3451b41618ea211b2063c0c70842160405240c783b602941a9893d014a06ec1a9809f0842058446288cd119e0fac063837f055d06ee0dd81ca83b728ac0438a28839728a40438a2a8377076c052809f145205843f589b306a6108439b8b9909ea28b451b8241104a24920b0c0a500d6027c0e5845906a604dc5da81bb069211042248001146e24ec0b041db814a0d4c04f842103b615340b08ae9176a14e20edca29014a0d4c03581db0396270409b8bb517de08da0edc0a506a627040358421146e08340dd853883970294210853883770d4c09b8bb50141065e4af8a3082c726bc278411f915a058a07fc7310455033e295881e814b029451440a98b2e232447440a5814a021c51540a792d62e52052c0a506d60db449240a5811a027c03580a504fa02b406c8521014e13a405488ad019e005c1c540cf8812097c27d8243185102a604f80a501b202b403580a709d2148413e82b90715029e13e8a37041a0e2a052c42107de164404f82a5014e1f9c2a68795014a2a2464388c5191e2a6427440a5813e029c2a681610fce0a94456842107de164403581bb074a30fc17b80891aa6047c19a87011b721c0c71089431b46394c1f5853713a60b8c1f88bb51992021c57484fb08822f2c22882e514e6325c0528a2d193e195423d8c5d01aa27c405482f70112002c1728a73192e1f9425a88130a56207c2bc86e7177632245ee8aab18861adc6ad8bdf0d1a1afc6038c531b8a36b46ec8dc1073e37541e08cda815332f405488a710222a844078480815310842c887e70f2a15341f784f1135e23d429940a5915a15343f386fb0a4a029452981ef0a4e229c07f880f1119029e152842107de06ec08f809f00d6076c22d853702662ed457480cf118a072c4f18b21145a0c9c56a808d0812249436988d104220a74034823b051a029c2de80a90d2a065a22dc11f00d60b6c3f580ce85c701ac106808b07150a960358a37041a2494009838a837706ec1b5836d124906ee04f806b0c7206ec13e80ad01b2148427482a507160ae600b82d711a2109c27d41bb8c72027c0dd82a50fea1d6a0ddc699023e18e4210809f07de076c33087330572257c19a806b05ae090c36988b5066e0ce41498a2d07d6033c1f888c508b606ec47480690d2a0b8a34cc92500260e2a34ac42d009519865748bb507c118e60358a37041a2494009838a82c729ac251411f823e28a20b0c17710d1047e0b0811f012a32ba08fc11f0fce28c4448809f14561534456876b1119058608f87e714621ccc0b18a3702c20a940438a2a854b1f9c448895f0e66027c03584210a9a22b444689d30a6e21a45da8ae9128610fc3e88557084e205c15285970b11058e518895f023e224439981f902c6021c515416380d6083421083ef0fce22444af8733013e1534456888d13a614dc1c5877110d22ed413e8ae904d6058c3fa86cb085228b230fc6eb0d29047e08f836b06da249208fc421023e08d45da8536823f108408f8bb50a6d047e30f8a310e66354431c8a2d011e332421082b917960b9464f816f145616e43808db91c42027c3308d510af228c439982b919121f840448c951956330462e89f107461f9425a816f0b721c046dc8de11c421fac1b88e7f128638cc6d1811e8cc319843868b988cc315e464487e1011232546558cc118ba27c41d187e5096a378473f89430856368c719811e8c73187c3768a2a8c3f01ac51b835f041a022c1c54533991e236c4d78a990a6517265d2884d0b9117de37385a10bf515b62ce89330cad133e2858698814b28ac37d80a4816302c466843898fce272c4258bf486931984050431d949e187a144c28905161b42157c6c9145908de22f8ae90892313c11b8a2c854b09f42908a0d071508de1218292845307b42fb41c78c4a17e2068ca310e6627045b68229098e21545a0409f9452027c1b6836b1249027e5148087013d02ae42582368143313c63d409f94560a9413a84210a6e2ed4099812b07d6267c1f7888310ea21fc4438ac3140627f4502806b0ada235c2248a3708be))) (q (ReplayFast.packedGroup 6 0x219c2144b27822e12145834587946e13fc2c3481397ae28e21b4c74f12e62e8a16ac74f164d08fe51b823f078605a202bca3305aa015a168c36905a12036406881317e635ca55acab514552e96457874917d21ee2317c97316c515fe1ba862e869328e420089ee81af1f2c3e483490afe035a0d5c48503552e660b78a2c8cf730ec518467990ae1b4a2c9cc5918ad030633c867b0c2502e605c80c101b6196c2c94b0f961e28ba5c8c41b15cd2e2e518802d005e0a325c3c04b17f12e0e242847d146e2c0c310836e8b9701842e5439b918e0e6a5beca2f0dfa156a5b9ca330fce155a5b8c8a90e8e20e25b6ccab1981253e4a4894f148d20fe4c2883e860728ac3828302944b28e4210826314492be62d18b2915f223b2279c9330b5613ca3ecc08f14511186202846104e51ba651580e109aa04843dd420b945622b437e8ae10dd2137c3bb87750a42290c233826a841328dc3a2820b04120bc20d5c11703562b2a3b2ca37083610843b2874512021f625b5c1070f85047e51586fb0a4a047a5a5ca3904ea15625a0c8ad12f52b1651686fb0a4a069a50fc5ab18e9068651b893301c6037c4f188c5143e0e1c0d08a390f262b12577c7ff15dd2cc660088a6918311f4287410f821e230238fc26b0b121c7a429ca3300be117442945ff8b4217fa4bec97d145500f626f803c965b023c5144b218fd61fbc63d4b1f96d628e258dc6fd09c6186a585c41b139507ce0fb81f303f617045154a618dce2982582cbad19092bb651586fd0a9a1ba2573c5d50a6d04862e38497024209ca568c5a114f92b1e08683b8958328bc2e8877a908b1484422469395a217ca345ca2b116629020a2c693028a1a2a558ca2b0a9a22bc2e34aab947209a44b54aa3890a278c5514aa1971628b254fc22707492a4e263820c92d728e41fb8cea8b17258c2c547e389a618941b746bd91661d3c4fc88390876148454586bc8c671f8c319896a941f05bc2db45699456137c45987050a4a15a227cc4f9146d264e135874717a5222e51c836d04d21c2a43bc74100b91e4e201841b07d11c7e59d86ee839b28b44f681cc82b705d40ad445b92c2116a360c36d08110c762da831c8c1b28c44488b6c8bd30b3438f44d1947209d455844c380d214940d843318986134405a42959516283a11cc8a901221ddc3fe8239111a28143608a2e847321d411c424f8c1a09ca126c06100be2fec5db8a69093108e646289730d8228bc048887714621ddc4c98a3904d202e405683310e9e22a44f180bf09ba2e8c48f8bc311161f1443482b50f2608e42018295044e2a4c12785e904992a4e5148489010e28aa4c9c0ad017e264a445c877146202443bb8a3904d20cc43a788a907ee25cc43441af835e1a72434ca310f721f1405a82b510d121de43b888b098121de43b877711521ff4048888c90ef21dc2604a8d89ba15520afc06302be091a540cc81088929f646d85f494f712144f6848b145927be51c841906be0fa24b7cbb50a8d119e26f897308cd07660f681d9095900264b78008917722bc330400991760022242c48513de28da53bc5d1061e31f45e247578eae089c1474a699466037407184050fd61d62355c5790d5628b2529c26b09b2247a212c8b50552124a17cc31f05f10d161a28c6301120bdc61f8a7d18c9101e5188961080d0e2e2128a328563098c15840b1816228ca132c38b04c9108e2118a32940f05bc503487d86be21f21b1c92514510b3e16783628d6f0b3c35b496781be259a39ac0d90e69290e6698a2a8ea71d4c518434984a60d22157c8c7055d1bbe46386ee83271b9c0c941ef8fce07ba520ca531455169e1b485a6944b2d2c51c45078a0e28ca510ca41146511962328a2e9437335c5194a0d998628e21adc97106b525965fa8a32904b0da40c08afe8a1f143c21f468f8d1e28b230fc9650c3d0e261c48a3286af0d5c412456b8ad628aa4faccbd145d0df63f6837c85bf0b7c6e649d984d230ea165ca3705961b2207ac0f504d5274e0fb86fb0d39272e51c853714f20faa4b5c96b056d214e4298a32884f05c4213899b087d26f60ce8546936f2b1c517497b93da290a49ec9cb139e291a468c8d1146524ee09e8536924f278c42148f584da1cda46bc26d0ed62bd451848d5989e250a468c45d02de28cc02f82f305ea016c03980408b4b2fb451745938b4a164c4ec4169946e0eec53b83b681fb05a407e48a5916617c244fc1f303ee07ec5498a2a90fb11f466c42df9b9e0c1c16f433986720c62306c59d1589152651584d90a921832434c79305212166519822508d1214e10c82f2904f100454648179466117416682f2868f28b40b78346902327b428e805c901f174458b43e1947204cc1b683e08f9f28e41fb83530e151dbe5b9825e8e7f22a44f1874f0ffa27e224ccb41093223c239bca3908060f8a38fc45f13861122389c85310b2291a386ca3708fa2cc237fc42713ce10fa377c727163d1af64b98bce8427084c11e46bb945e19243e746b786c6310a068ca33146222444e0895f17ea249c06846b19152150224ec8a909391a8e6eb8b54832707b453d8192858b10645b842bd8006160a0cbc227043a08644748196857706f40df82bb057a0b1413740319462100400c801b006106e608a81fb0371110e221826b08fe1c7a1e5c3cb04011a663fe8b0a8d2b) (q (ReplayFast.packedGroup 6 0x2ae42bc8c4d1c42329c350880d0a56207c3c1829d0ab607dc30280928f331484515429d9c422f343738c8914522eec14e80c31aba0d3c5d28bf51b8a37645b48b3507922d546ea8dc11b5a314c5f98798875f05dc1d78bb3145e05dc46488c7015a1494515828318010ebe29188a6850728e4462836512de151c38589230266100c15c84fb075e0a0c10880928507089c1418a31098e12da34ec8c506ca26340bb80691226242423e817f087e0b5c16c88b1075a07d445384dd094e07dc341869c990b0f344054c7d81da183238ac715149d301e4d38654901711f40b7887282ef31f451588c5122224341b28177101628cc63e8a2b12222434459805c82ef28bc0bb89431166301a640c8b300b9202e63e8a2b118a244c48683651906202c0b88aca98fb021c5144c7195d2239a632c57f0e1d310e2638ad08eab1ccc4488754985b035c3aa4c298ffe0b525e7c8a9179d17360e185cc9823327438746378c6e28e20fac0690a42148c5158a2d03ea05fc34e4637880230b21a8c9330c6e0d42512c9730e9e1f121facca715990b961fa826a807b28ac2a6803c82bb0b9462b8c0514fe31ba093c12702ba3144512815d14fe1f6466480871796312461f86e70ba20b9462b8bff0122322a0aec0871796312462c8c291822315c602815d18c9304604387d919922f2c6248c2918221ab43f282e718ba075c6218c3f18de1c6c6264c65987e31ba621ca25024d30a63ec8cc9010e2f2c6248a2b183a2ffc32186e701222df260ecc49178530460438bcb1892269c6088c51024e021c5e58c49134e28946064c1198b2315c6028c6f187e05745e14c0d987e1c6c6524c098e3631325dcc3a31771301e02e8a3297ff1ab44d387e50caa31923b2c4170ec90be617c8a328283050451942bf98920afa5facd8b180d2a5e6c58c0c903b362c40e47998f323022406ca9710192e9654b8d7493e327c44064b8b93e235d21cbccbf072d2dc665f8c42868b0d1464a4aef868a325a005c345001502260448c94934f022464b46ad8112002a1bac3750d591f861ba87e085cb0b9435647718806106c1f5475b934e28da158c2b114610c764af877084b7174418e41cd839a28da12aca050eb5094612a825104b628c4252876b06f519ee5f4867a94e70db4608458d8b1a28e2349c8b50d25294e5c58a28940f036c5d246e981be1ba24c9cbe913250a5606d829493a32ffc51742cf80fe294a132c2cf04c9259e60e8a2e92bb2fd45174719825a1c6239ac7fb16e113ce2798a368ae327444ae434d869a281a2b7c0dd12cd158e2b18a2a8a3f02fc39a40b783ee01a405b856e8173233c05c44258a3e19442b8410f82d6043a0ecc8ad15dd057e04881d880db01b40af434988361092157c769055d049e0438bcb05ca1f8451580910fb230cc6a98c2914e61bf42d98bc3187e2ffc0008769124a049c5708349146d30a60438bcb05ca1f8404487d91992333c6144b0592fe327a479c5c7160900f601e8a2a8ee3168444a873313aa23ca2ffc5d1149e17fa377c7710ff61bba631c3dd0a5930a66148c6295a31b9c5684bb98fca2ee2631c2e718c63172632cc5d05cd2ee65dc82e698c7325c32a4c33986602241ba87e09867023c6194c4985ca1f822d7c7470b5d30ce66484b5185230cc1ba87e114e62f0c61f8a39141a0d7c1ca4c3b945a327c2bc8b6c8d2f14944f686969867327c516800b0af21fda614c00b192e1f92197ca33059a0cba611c74f124d119e2ed8466983b176c36744678dfa119a1cec08714510de61ce837885c70b8c518467b84da2a2c33d47c3894a291c4b487c292b72bac080836e927305bc07c48e591ca00d2003c6f3000d1a362e8874f109a21243468a4f12ce1f2c4ad82b712721012346c8490d1a2c72526cb6b149930461b58924963b25cc5c9830f04e505063f58273080a29a40a0883c8d3f017c22e841f82f62c721bcc69f06f1014e00a800d189e014a17ec41f05f90c764b986f9063930064b98c9897f711745198728962705bc50a46738b4601843398b1297f328cc4e0872914212eae515807f1755157e3f4855e874b089c39983a49177153450288ba8e6b036c2548734965b2cb404884ac97eb15345be4035806a00cc2fa4bf193aa0e6a5f7c525115a20e236cc6d91586132a5f6ca2b09b21bf44be4af1918e1f740f48af097cb045c6074b6b96d61ee25e7c76b136924fe0438a288f471e8c629493b838a3342458c93b147121ce22e885b86be112a3cbcc5318122fcc3cb4859979e28ca197ca33065e216241dca33179e313a12eca2b10b624fc1394259945622b4181425390e629ca003c25d04b609641298623172a001a229c26d04ea09a42298a308d27149441d45f98d2617e2229c43b08a625cc26b88b08de328b406b86f109490f267108e2707910fb613483ec97bb22d445783188e330db4579458d8e3216325ebc26d04ea2b825aec95f0ad92b265c98ac916b92f4e05f80ad12be131c53e46a7890a278c28741c38d4e070c51648239ca628e40b78e7f0856208c1a98cda97a30f545f848c186be2302302ca2d08fa18125e7c32f10a52a7e0478a2e938b28cc4e289c1153e170a038ca3100661004193826900e11a5651784b30d292f164b98a369787314438d8592977318e462e4ba988fa2d1a190c9630641031e42680c6974f) (ReplayFast.packedGroup 6 0x9a44f288d30e921f3c2a3809b06da06144ba873718361d7451581170e9a168c53a8a33059a0c7c5ee897a813702cc5178001013502ce1578a3113ca025c4698749000205fc04882af146209a44f2809d012e234c3a4800113b20b3418f8a2b0632002437d88b50fb202cc0ce808b145102ce4b986e90b0a27ec2a384f90a7e24b449780b282ff28cc39489c102422494514412184d2222c1b687cf0b16168c099818f02f625cc49b40b38a3215cc2b1409d817e036406d8443013a28b423f874911a627940598b2f11c625cc3ba8749125616b41e040b3929a2d04515409d8fe228cc3a4880914620c7c06d80bf08fe1cac04b8001013a015c0ce409d813a05c4454873f0fe228cc1668749101228c43ba80db017e11fc391872b012e234c05989e30e6a19f44c8817101b602fc23f8b1111521cfc51982cd04d2106c4ba8539102610c421a82f90242093c1808c208243111402589e308c502ce5b58895070e0ebc439409d81b602fc3f88a3301b2110c46980b313c61d244048a3104d21dd406d80bf08fe025c4c58a05013a28bc3e7898d128204d40d0841b078102ce34c88e310fa25cc1c3409d945e00041b6809a812f025c51580871451025e04b8a2f09e60d7c4b984df0dfa02744c48a310ba22d8c3098a2d123602cc4d28ba91466137c0d18b93172d02ce4b98a2f0dfa137c2e88613120a246c1b78091095a068c4698359131626845c985e10bca28a44778b97065d02764b984df012e28bc0b78a2d0ba22aa204bc973012e28ac26f8231013a05c40bf80b3145a2aec2da84a6813b13cc1af809d0fd62d1c519409d812e28ac45981ad03ee25cc04b8a2b09be13cc3a487bb094e185448d8a6d013a0482118c4f306be11f41d48a2d0b6a200c11841ad812e28ac0d68069116612e20d6c973012e28ac26f859b035a1c1425341ad8b36025c51584f306be06b4118c97309be234c3a4856113c622cc5eb8a6304622b9c4fc8a4f0c3113ce514808709e513f65178649147913ce4b98a2b0e9213cc51987eb145215844f180c71092180c0478a2e89e703644b98a2b09be281c4c48a3104d21d2446982cd063e0c6445a87bb145209a418c88b512e613cc51584df011e28bc04886fd0ba2171c46f84ad11c21bdc32f87610dd613f2458c7eb13510ece51b83b3154e0eda444c47308a2216a41bca2b115a1534418c6fb0c951efe20c8a868f331c9c41b478d928e09ca3c3ca2b09be23cc55a45e384d2178a3c2ce4312a23912390c40107d91a963c68a9a8d3b10cc369433f864e0cfa346c71b0c5731bc387460598aa2fd45f98d6e8c071bf42e887168643257c1908a308adf28e442b85468577180c15d8a3089cb328451b437586ea315c6028a7f0afd11a62928c80879309a451c43c1915229321d7c48508fa1d8a1cec0910e410cfe0178888860b30bc3508b71058315e4608429d864611a2141cc57141205720b4ca37082e05a2138c51b0581096e4af89f683eb28cc4ea8758831f28e420c83e082ef2a4c518413f909618ac13840c58bba31d2051c1771472244448480a304da09d409f80c5012e28ba09fca2b0a422cc2097c95f1885031651c80a304d228c413a826d02ee01a4484836515c228ac06282db059a28cc399812f024a148c63f89190d4a0c143ac85c3113a1a32097ca39014609a451880c5059a28cc399827b08120b6416d8909122209d4136856f04f205dc4638af706ca229c48084dd151a1efc41887c7027e1a940a3855718821e143c3812f142504fe516851d04b504be47d80ef104903160518a3904ea09a4518827904f623141b28ba718fe229c54688a51451028e0bb836505060a7413e8125027e028c4e583a9075a07d451780c5059a0b5c5198637146231fc35288b8818b0d9446280a313960ea427d40a3853a05dc05183a9075a04bc51c80a308320eb41d48177053a04fc14188c500d224341b285d109f60b345198b110a46145c63f8849018a06ba097c1f5145d03160fb8b1c814730fc17b8177053a04fc092812f015a09f41418a39118a01a47298e7f1222243446383650a6e0fac1ce82cd05ae25bc5198da3027a36e40ec8c5117861c045178cc90a4628ac5e6871b18de301c63f8bff193e313462e847d067e0c9435284e50af2329c0518451117238843508a311aa620346ad83f10a562e940f880c5103e0b0c62a8dc51bb20e7c0c78c890e1e2f7c35f87971b5a37046ea83c1166a0f241d5879d17760e621cec177053a23141b28523145a11f427d418f945e063c56d89d0853b0a741ce8a2a853b229c1418a391222244c4848365075e14dc5738605176a0a7463a8a2e8c0b23140bb83650a4a28b423e84fa875f105c4578ba2853b24241b2898d0d3a2a82141ca39118a244c48488c706ca2ecc51783af145a11f414e88a711b61e6414e8bb3145e231c46d88a704ee0ebc516817700d2244c484828311620b5c20488670c0a07dc26e861291630ebc51688c508fa0d9427d4799945631d44b784fa853b05dc3cc88c5075e28b423e836509f60ebc516827d14722bdc1b282cd05ae28cc352829d139a18dc39b83e314620fe43998b29104a024a14ecbb319920ebc0bb88c5145a14845e68c49147225bc6288c1d180e31745ff82cd14661c046dc8da305ae04bc09c8c9f145e37840348e531cfe30fc38d8c6f02de))))) (q (q (q (ReplayFast.packedGroup 6 0xdc44fa811d018e26745a7428f94620fdc1c1828e844b181451985e9146209a431586190b4208945c282cd064e089c0c24635810e2b84515422594660b34193805f044918ae201870a8c33181451982cd101628da2b0c8b30f81118e4af86e70b4226bc5e9816f08c50dde4ea8a3708320b2c23e811512be1ccc136891904f609e421b837108c60b342048a1b012629c41bb8b2888c716844ea8a3708320b2c23e895f0e6610ac22585610702215448a887d08c51856136876b124518165168087012213e434544cf81ca133a2f9c54d0df616521f3c96307cd1796515854d148104d6166813487d3100c1f442f18e861f1c17845bf86da024a2cdcd511462359c3708c5e820f27f408343518b5a0d42026c04d0f0a291a1c2cd67196e154a1bbc377070916366ae8d6f0f45070e65a81c31965161e01180210d49160606e80df18cd15c600c801b0d4915864af8561146d118e519840508c5158612d848d078e0d2c3db455398aa337417c453f856e25243c6426792be16441338a308a731d5451843cd946605ec1e6883a8a630b6c27d452989b21032083c8970ae1040608381010e75147e4188a2a888710641af84428a0322445b9447588ea112a27cca2909be021c51544f393da148c61444a992c227ba23fc5a705b2215c4b744638a121fb445f444382561c8221ecd7d0fbe1e9c3d48c16887310241a64435987e18ec3154431828a09ca19fcc2f03590ace3cb8dac8507316414141bb993e06ec516426194620984159833e882b275439488ea87eb0d7c61c43af84ea04f21d4cc53152d077e65b81de85f3356c17c438f945a354c5e38605035a356a0ddcc4d03750cbe6268c2e865719fc3408838863f28dc4fc8c78860332441fa42f9974a181215dca3906be154a15cca3906a6296a157c5011ca614a2112ca33044a115c179429d945a00642df42958ed21e6211dc827146108c63128634843f28b464f857918d1072e22c81ca83d3199c33487d083bf31545488bf483bb15e454741bb994e06b62bc86a0834330d44328598832b257c58b8a4f047609ca0c9c7e30c15063e517854d0655061602f8996830328e4009800f025a1632020c1f70df206ca00fc021003e00640f686e7008228a20a0c3151bc104f651c8421139504ee6ad8b8a826b115c2244121989e320a073ca4f04e613242fc402b805628c43b4879881b70a7451940b3939a2a9204ec5d11879026e3738580812f22cc524402b8056333c514402b945200ac3b487988057000401c8a37145a0d7c1348b1f12d6105404b802b010e28aa015c35f04d211f419383f7051e00ac433809b0baa249409d8a2f0dfa1b9c596409b88b206ec33682bb009e283a04bc039146e0d7c1348b1f0baa25ac20a841b17aa28b423e8001044a28cc04b843d05b204f43a38a2f14520c9c0dd809b010e28a204dca2b09be22cc37e8bad1896124c5c98405022e0aec261849a81331bf45d6811d17262e5a04bc039146e0d7c516847d1625024e007886701cd015e459897a8073025c46987490002036401c8a2b00ae00e4515809d01b2036c33d89d90f3228c202bca330fd60a5439489c11462024c4f181208073026c1af84390072027404b88d30e9202cc51987eb116209b44f18057016628cc46987eb0e92036414a84df0131015e18c82b917f2225402b87628167026c1a98439030200e404e814104da1da40598a3113820c7c18c88b5026905060c0851e8137060428f81810072026c516809711a61d2413687690e1628c420183f7045e02cc4e08a8901fe050466c84850a3632020a0c9e3028102ce3b48a3104da060404e8a33059a0c7c0598318830302740ef87270e5228c45198269059a0c7c18c88b5149502ce04b8039116a02cc5188bd5026905fe6ae86be826b234c05f80db09de146c44a88ea8167026404d88b5007228b44698749130e263c3b387b110fa1d743b181a90a61026645a8a310072026c516809711a61d2404c836d0266060407380b30b461ee40f481df11ea2f5457c88e91266261c2984099813228a2091c22f0b0504764ca899b13e900e64b980388167106c1b6813307c2060407383e90f2628c42d1838f055e1c9c4c78b848133000449240578836234c3a4800101b21fac14a8a3107c2249451440398e9200e4080811d0f76026451440399452026404b80b3007228cc04d8a2d00ae1d243dd84d5010e28aa04cc087116628aa02bc9c10ed228c45ea81df03d2234c3d087db0fae048c02b8403080223c4497816f02fe02645ca8a0113be1b7435a89b28133174457540578ed228c4000888b124a28a201cc0b30ed228c404d8a2d012e000401c80570806222c4928a2880af28c45ea8001017e036406d8ab70b4605bc514892514e6039a01cc749013a02cc13682cd0ed228c418f8319116a276451584d50f76048c08e809703d2000c04d8a2d000204d4201840110fa05bc0c2816f063e00e404c8057145e087c2fc85a30b4211740ca4185833a0614516816f08ba1d2451584d50f76048c08e87d70fb6234c05f80d9012200242fc86e90b461bd40c9858715d627ec4dd86c31611061666381dd06da07b442e85a30be505fe5328a28826b28c44458925145102ce04e874916d622d43cc8a3104d222c451982cd15f5026e04d80db017e12a204dc097016628bc09a82af1462) (q (ReplayFast.packedGroup 6 0x26b451842e58b421b9c17244238c4a0fec39343f18dce174407183f0881f174437e87e30b421b9c3f3879507e2289c36c827287e303ac407866f082a0d943b841938ba21bf40c9415b945622cc26f8a39097a1cdc15c84930e8e1d041d28a430d5e312c0ad807e85ff1d644728682834306846e742dd94720fc420783ea840728ac2a6820a82d315cc17f410d879e28dc16e8169021a080a18dc8ad09be25cc3a78be90f8906a6527827303520c6a0e3c5a11466257c4488733038e108a294cc3f0d1910562e886fd0fc6123c44a8a4f082a14a41b7473b84e6293c4ad47358fce1e5238ac8a91829179e31285e6835b327c5168715035918ce03e8707049216e471a87388c532b245c744ff8c52186a231c4c90f3d0e0e27f86328497368c17c8a3b1b4628cc4eb838308c6092a393c4c90c4a26ac0e3472398de15c2390ca2b115e335238cc7a5094d071e26481c68e0b1c1452c46a7944e12143538c628d7b25cc33786bc8e2b30746288c3f0e3631bc5af40d1946228cc3f987f50b120342384c701167d1a4e1e788e68b07160c3494535987e0bdc1c286a10a6a220236cc0bd0d4d19de42686828bff359c65b85fe85f7086417d41c998ba072224acda30b1a370424a43af9c8e19dc1d7439797d61c1a0e4c38503920e5a005c34500151b5e577800a85070a0c577423382ce08ca2b8c32f035a30445b841d38b0e15c40e944959b4612521adc8ab06b50e0664f8a2d0af20e02357ca2b11661e1a1b4c8a906d117fe6b386d90dba337451d4303993a2202159c303145505fe0bf82b2860f1c0436b41a19ace368c5198ccb1962373418381a10f39125624a80e30bfd16366b3858c892b368c5198b57092a17fe6b385fe8cdf19bc559830e8c6318c409f467d9c8e1aba0b2cc8902ca0a5a1a7c8050cfa1ce2132c26506f235741a74283983a312414142499c9a0922357ce4d0d5d0cb6725832c8e0f392c12446f59c5238e2371cd5d17490d4672983508d67394c35946dd99be207a36cc81d103d1b5e40e882083af31340eb46c398a636ba35ac1ed03c21b5a0b2c6b502c9088611087728d0722fc34146bf84422cda295c4170a5517ce4f18a7a8a7b14f4515412f8be628ba05fc0bf025d16fe00b85be8d6b04d460446ad87420f1a351cc5d17720f1a34cc41b13951a160208b8683d70a540f5434b94720d2c451430389b20c0a341c7570eb11a063ba8c0a8cff188c3138714826b04d42f441c983921a8233ec30716ad19ee39989c111d5051651689ed028a106c21081050a1a22543b2447594662704383444f889e11d233bc6191c41199e50087088cab2ab4723452b88361a6a182cc89145a327c2bc852b17bd0ab61a98448852f322461f837519220b24644871b0609088651883f704c6088415682968c9705c40b78aca8c6b0ed4422455386ca1d721a6cc51069902ce2008269016510c650c8430872f359c62e8bc70aa6315435081c302cd0b0656682c1072d0d3661f871b18c908961a682d914722e041fc89cd10ae08922c6c58d1b590cfe26f866f172d0c7e462831e82cb059438d833e8c570e6c41685b91c69186625f8b5a8c0b0b341a645ff96ae1a8c183879b0f39059664e8ca7145a1a840b283048bd31f845e1458b95de1952209ca3907e2104a29ec8ad0c9514d638d859285ff0bfc139452b8e361c3a293ca6f167913e66e08c67188d13ae42484ea87571e741d544ef8d061a1441c44cf810e28aa02bc74f00ad118e6e08581188d04d60ae8a090269115e4598a2309dd0e4e7138392878f359c40a8cdd13e10c3629e8dd706190eae6ea83aa875f1eac72443a395a620aa1cdcb3510550e4e59a8e3c870737146ed43818d5a1fda1bfc6ad0fc9002e00587e486ef0e8c3f243519cfe20d2196ce7f0a6901f673f807c85e71b9c2ff42e581ba133a09fc847027d0b2e4de8a38857f0fdc2c54093812628ba12bc3af147106160c28a32825f02b4097425184ae094215dc96f14710a3e36c8a2e835f06bc516425b8b3a0d42112caa51471077e0bd8718832f077c1c24163923624742ae4035806a28e209ac2bf18ad03de295882081271b8c2934035806a0dac1b68924806b024c1d7808701ee00d44c48a2a81ef024c51b854304f228dc302812b13d22492063c8b30925024e01a80871456181437385a117a6024c4ea837d00d622cc06388a70e9e096c172858f09f223dc24940c7946e10641be89d50dce16845e982cb018e0e041e3837f04b621541128448818f28dc20c846d0ea201ac459873306fa275437385a117a6257c474885509f2124c0638bb512de0aec1bb40c7946e118c0b1842a812728cc30280f7026a017c06388c513860c8c2d082cd08ae0bcc0cb839301262492112cbb50659058e48c8b9081ef031c5198323006a16844af86050bd20b345c282270309031e3028a33146e0b344054035946228345188bd5018e28c4112806b006a09a431585a10dce021c515837d13aa0e6c5e08a7d01ee18d2063ca31044a01ac01a874f09f209a431585a10dce021c51588b306fa275406389730f722f541cd88db14fa058c07b88a6818f28ac285851b0cee05542b54035946209a43028a3708fa00d44b789c6806b08942d08a3104d218ac3028a3708321b2419386e70ba200d4147846d0ea2021c515896f135e11f40b7808f09f6) (ReplayFast.packedGroup 6 0x162c62e89f10dce174451c809904c602f416387ef0e0227541668da3019e046c2dc83f10fc610140d6848f13aa168451c826306be028c46c832102c624a45f888f9018a10320d6ce33010e2f2c0d682f913ae0e7c414835106e601f43838beb16d237842b98b0e823736e46a9808f145e28c40938cc9006a314461f82f70e36164c2c58c5d13e20b1c38080bd14720264131823305860b346d180cf0fde38842d086e70ba228dc71a835f11b20c8418489af080a021c5e581ad05f2275c1cf81f5145e174437385d313aa1bf4587895d115a280c322811b0e621ca4139840d01da1fe20facde1064e2da45f5862b06a20dcc03e87070c7a2ab456a850b03e90b1e05e82cd14650b0e0438a2a8467023c51786490dce021c515809116f9026605e809903e30b5c51c8a3104d20b844924099811e28bc2e886e7013202446454099811e28bc01a8c51187e0bdc38d85930ba202f417682cd14661c046d18db905b628e451882691bc2359c0938d53199228b464f858b18ba27c406781f10c320fdc4bc82a903762d7c1c789d716d2138416180bd146207c451c826907ee023c517803512f21b9c2e882cd14660b6c04c823285872eec16186fd175a2e4c5cb848509150b0e0478a2f006a1c6c61f8c51199228ac5e680c31aa628c435c849507460d441b9807d0e0e31ac55c8e32855330fc628857e8467021c51541f1817a0bb46dc82cd14661c046d18d53011e28bc5188127199200d46288c3f05ee1c6c2c9858b18ba27c406785d113aa0b6c51c82691bc238843c181f1011e28bc3738649046602445be4233810e28aa0f8c1f10dfa22cc11989730e9e0fc43f18c4b04e22604301890b01fd08ce6288c3f05ee1c6c2c9858b18ba28cc3808da3036615fc0dd41b39ace354c5188a3b070a06ca0f8cc51187e0bdc38d85930b1631746b38a391aa628c45158bcd035a28ec1c289d716d206cc2dc839b06a20dcc03e870717d60e4c7198b5706be07c46e041b393ae2da471a823317d6390c31581b2853b332c6dc8dc083ff0d1464f8a2d1aa628c42c588810d46072415441f1945a11f45188c471af635f416182c702de2e2431f844700ca0a740ff81f0855f2d5c15740b3816628e2154c0f713ae0aa2107c8291996083a176c315017908ce71a8a3713ae2da45f5882d06a20dcc03e87070492391451a873907a208ca08dc5a113aa1b9c2e8840307ee174c18489af0bee10145b987590a16046a170ca3906da181a15fca0306b50abe2708c6b074606ca154c78305072da411dc829041f2fac0d9c351036504ee359813a817b023c51780bd145a1be43218091147904ee1578372817b28e451880bd047602441348327011e28bc01a83190bc622d4045808d145617ac37e85d1027600cc2008b0b13960a4414d84df05dd04ee0478a2f006a28c405e832704d2174462885e317960a0c60e8a2b0dfa0c6436c823b0122049c6a98cc9187e1c6c37384fd18de322c0dd81d718ba27c4176813b05522aaa09dc6d9017a023c5178a31064e09a4045808d0bd600d42f18a2b0dfa08ec0488a3d0e02354c0938cc918a22f2c1418c1d0e3630fc63781d718ba27c42e886e7191606ec09d8db909fa109c17687030dba19140b887e30f9a0c6445a8de11c420fc42d08783144e208c1ea8b690a92275c28d8c5518e609cc6d182b5041e0b8415f86c685df1f543c342ed9aa631445e58283183a1c6c0eb8c5d02761c046dc8a2b0dfa28c41348319116a37846b385ff12e6137c5d68a3b0b8e319c1d489d716d21384411423b946e02f4518808f145e0d7c23e89c70bc6024451586fd147902f605e8a3883671c1c03e8372817b28c40478a2f006a1b6411d81b304c61f9c05e83f7010e28ac1a98a2f0a9a1bf42e886e716fa1f8c21383eb0f2a182c20d80eb0c0508661938868817b08ec36c808f145e27543f38a310366098c10c80350dce16840438a2b0a9a22b45be82ef006610041768365017a1054285867685df28bc2e88a2b0dfa1f8c0c789d50fce0fc42b942ed8ba21bf43f18b0b084e0c3c51341b78bba2d820d9c08f0db208ec2d0876d145e1b9c3f88c03091e27544b983690e9e09ac5e089d10a120bbc1ef81f702de01a456d81b3164e06da11dca39146e08ec23e835f09f508ee0478a2f140a024458a41a18342332a10cca39146213b40478a2f04c61544207803304760ad4247821914560bb4323831a85db0864515808f145e0bb437e86e7051d0bb651884ed081e098c019823b011e28bc20085df05460f9210cc4ed1462098c20786d916320bb410c808f145e020c373839d0102219c5ba440f8aa228c427682630db2023c51780350dce0e740438a2b12ba05c428188ad081d0e765178a05073915464058a3689db28e436c873f011e28bc3f884ed06d22f02276c08f145e1b6439f8551140a1684405876d0dce174414781f70fe2123c4ea89730dce1d3c1b4826b09da05bc28482ef090a0f7c0348c25160d15460478a2f0db21cfc2e8848f0fe215441b489b68e7f28e451b880a8db328e451986d9011e28bc0438a2b0dfa0aaa36cc08b011a17ac22e84488557023c51785d10dce090a014c02905550cee45a833b145614945d5468d9456153408f41f5844e07d2341c27114e115ce519840510ea08545b9850b155d0f1651b83c5158d11be4ff846e897b))) (q (ReplayFast.packedGroup 6 0x14744ff868f10da30b20d3cbcf14322c340d3439198fe24020e6c41b145a1be42868417146e07342578c7f0b6a2bdc28e8764871f079463e8b5286df28a4502808f145d0da6253861d0ee22ddc527435b945a1ff4292846e869f02a413543498836303a1a0c9731456137c37e8ab10c050cce1e48608859f260c167432f8e8e11a218dc7eb08e9058e7198e3509ea028c32b40d388b2314461f8c6f19120ab438d817f043e0de45f18be10afa034c5fe8bdf02c6327449c8c5118de0ab438d817f043e0de43828c6c8613023c5144303945628b429283030a9212aa181ca2b145a14942a4846a860318841b742ff86ca0d7c5e2869a85e727bc2b784031652232a04cca370a4a28b423e8b45013106be0348525145a11f40d742ef912a0bb652782730b561732080c62502020dba058ca3112be2e14054859d01610b965188615066612da170c6e503290b066448c3f05ee1c6c2c982c10afe0cba160cc89068a30fc17b871b0b2618e42bf82c0858f28b423e8b88856b106c29b42ab945a15e464f8c891892022461d82aa855f18e435140518b4601441f388e8835706ac1db4035806a28a2156c15d18a21c6c39142ab82ba0c0206dca33043a036a112ca3311220892141c1c30d5612c211dc96d12b214fa084ca3102120dea119c5b31461089651887331275080e1ba888116be3224101857e841f28ac0618bd9179a059435b8203806a3142029c3030d4100de22c8052805300dc01441e994660c8c0c241d58dea09241d7813a806b023c01a8a2e838f0d4c63d41ad821e1022093c459055902662de84c28127023c5178087012628ac26f8a2d01221a2a049c08f145e00d4049809d007e021c5158989146e071c55c8087011e28bc01a803f1456262451b8093038e075451984df0d1615142b4847d06be22cc37e89d50132049c16d82d9139a28845d7815b087609cc13688570ac204641408747059d02664ea85d10dce257c17285310131060e5b481da824f0d7c0478a2f006a28ac26f8107007e10ac64d8183123219e44e58349083616ba049c08f145e00d401f80871456262451b835f1c6a2f2c60e8c4909be1bf46dc86e11ace041c6f08c511992162c5ff8c5d102a049c04d81ad1466368c38080cf03d2021c09381ad007e023c51780351456026c4c48a3706be137c45986fd052a290c0d1841b12ee25b44e5826d044a28bc37e864908ca28cc3f5837d0b3e02e403f8b4d1036024c4ce83b5091a1e3c23a41e983d2166c0598b99085507a64eb8b6909c2076c1fc820f0baa04c44e681a3174e09e44bc41db9c4228d411d41ad807e28ac4c481d5146d049e01f80871456262451b8127010e06b2093c1d5157236e46d1803f0dc2359c0478a2f006a021c5e58c1d189233245ff881514661c040678c510b1631745158989146e0d7c71a81071bc238843c181db0b36275c093828283b728cc0478a2f14560df401a803f131228dc1af84df11661bf413481db03d202442e341e9916609cc23b87410efe1e043b480c70d322b420edc35f0ba209a451584df0dfa038421189cb0836024435741d5811e28bc51586fd0a22024451e41c7811e28bc51586fd012213f20d6c08f145e28ac37e82aa831f13245304127945a2e641b88a1b024d06067108d67070a275c5b48a3b188e37045ab83930c560d443198372828702cc2f141279c8a390c4a98232820f041c047876d1459041e51c810706a60ad40b881430fce080c0478a2f006a174401f8891010e192451586fd115a09d461581ad0302049c04d87e30d4d06060478a2f007e021c5158203056a19240a18107185606b43f381c702e22a8c01f808f145e17440c78a0313fa2b5c00087250abe07a442382af030224920e3c54b178106b651b84d1038d050e083808f145e0ad43248c2b1465041e0478a2f006a00fc0438203056a050c4ea87331122041c32286470b122b5c515854d0dfa1f9c0ed827514061b340d68511034a28da0d6c38916e607a442382af09a228dc38f8b8517da13644ab81d507f5050e0438a2b115a28cc0478a2f007e0ad432286470c9205c42a68035118228dc38f85dd17da152426c814312e62eb40d642c3945e1bf42e885c0856b023c0438a2f14561bf42a68a3c8407023c5178087145600d41018a3708fa0d7c15a8315138d0ad6517854d0dfa28f2157c5fd09c6217c33f42638e1237045b48beb105a0d441b9807d0e0e0d3c124423392be0bcc2648aac841f0d0415c827b12320fd20fac50f03ce017c22e81f4838f174404d8a330fce071a0cbc19717e63152103c39f041d07d65bc80ef1972077a0d6c76b115210ec512416398a214a2093c9cd0571040e39987e70ed622a41c48bbf094a0e2c423813f12da255c15b894f136902f651584d3020625f201fc08f145e00fc37c86430dce02442ad40998b42275418489af080a09cc1038540807f00fc04c80bd146228e413182e105ae249208dc2f9024d00fe516811b02c600fc16680bc807f28cc4ea80bd0fde023c51780350dfa28e41a98a3107ee08cc2d086e70ba2026413187af12d628dc20d87e30cde101417f850b03261cec63984850e620ad42ab86c70652019c1c88ae3007d058e0438a2a824f28ec4eb8c4716d23704157411b811e28bc01a82c30dfa38841198db91aa628c40938cc918a230fc17b871b0b26) (q (ReplayFast.packedGroup 6 0xc5c01e8105027200c414081df06da045c0238653133628b45c08a3716160314583874b04d5011e023845f1452041c018869f14660e941b680ef025a04140b881e701fa28ac05d80fb062e149402a803106da077c07d80fd14561494516819f062a13ea02aca2d033603a45ed8b2b00e22a72023c03106da28a4083869f03be03bc082817103ce03f451580fb083e011c2db80550252111c0cc814c8253018451980bb062e28a42e589c500e30f2c518403181f6041409c8171007a03f451586fd0a9a0c5c514808b011a0c5449285eb0002109c48085250a362af4516812901fa28ac07d81051452022c0468315124a1494516851b027200f400089010bd6109c0b886fd0a9a02ec18b845d146604d4514845d146603f451580fb020a022c0468a67124a14945168139000224042f5817100d20c5c216865b0966095426c8071006216f45858684826b0fd451b8b0b017a182c2d58a1f09c904a65ba8a5513462f9c585825c820b04141b58a2906da2492082c03d01fa28ac18484d1146e28a437e854d017603ec18b89cb161617442e0835910ea21fc290851b105e02f40b7894314660e940828a1f114e14aa082cb03080a121460c855681fb021c51440bb9452021c05d8a2b0dfa220c44283090f66259c59d40bb94521ff407e864f145a02ec3f38a3281fb2cec3fe8171100209dc07e845d11862dd207ec7e7146503ee5768087145102ee0b789431686022c2f540a7814e180a01ec317145203ec07e8129074a02ec516813d020a04fc4438875110600f409a836d124904d60958547146e04d4506894315d21cdc29b8cd108360b142d68b06827f04ac18984090d820aec6098537022e0d2209ec08d145104d64f68b6f0dfd04a65148a33059a2d0c0948105921e00f462740fd81f602ec516810510021f9c3ff88790ff603f40438a2881fb28ac2f28b4314660c24514886b090a04a40b8864b01fa1b2a094ca3308ba022c5ba410581f602ec048810506be110c46b8a310252021c5144129945a28ac45686fb0a4a22344488a3319060b3422e81710a4d041605d8395145903ee05d8a2d0ca6279c07d8a2b106e22b437d835a81f7021c51440bb82de0c5c05d40ed9ace354417b808906fe12d440a80cf14620dd431c8c5d0b36275c1038dc1188e28ec2b8898917b102ee51481290256151c05d80ed01f628a4092845d011a041207dca29006a079c191874f115204ac16684e708ba2344001808b011a17ac08289750ffa0c7a076ca291466049407d845f011a041205dca29006a2dfc5198125017628a42df812b05721d3c4548a330fce03b451485bf06d62492076c8d704ae25d439b8a0d0f721834518822501da069c453808d139104a651b83610a8503ee5148a33074a03ec07785a302562e1439b836b124904963f88a05047213a205dca2903ce117c431808d020901960df8059145607ec03280bb109e15041e9410581162dd42f581ac820328ac5e680c30269035e22f845d117205444b240c180e60612033c1d1076900f65148011002a0dbc2f58309145e272c20d8ac3140627f400080c1080223f401e8417146e04040b781f514661f9c15188a90e9e0804082822700ce13ec574848509020a9406b85c3160e212409285ab0b6209cc1358be909ae131410c4105854e005c00880150665040600880150bd6272c01e8417072a28b201ec2d71152004400a85eb15ea100447e80331396106c00084fb090a21643f38101002200542f589cb0836100447e8af50ed6021c01e410181ae0c9c148810108fa120451b874f160e2e7c65d41018fce22a451686f9036e2d4c50c898109ae040430b863115c9040637c85230956184a06bc485109a261457240c186de004400a85eb061228bc4e5841b002e000451880d7146622443f381cd002200541b785eb061228bc4e58417146e04f406b8a331462224420d8a0313fa1ccc0a2816f027e0304242844708be14044af85d1061e040420240c186de004400a85eb061228bc4fe8a031396106c51880d7027a105c0a2816f027e17445178107082e28dc0bb81cf13fa280c5198a310e66105c51b87e711222b0c36686c502b203042d58129128a257c08040c1828a28cc5188417146e1f9c00081e5146628c43998389082e28dc3f3841b0b6a0304082875b071e225446e89570eca2afc1c541e582b216ac2d885cf04d6198c26283db080a09cc3a2833c839f28cc3f3841b051e28c4399889112be0c3c2f78101041a21ec58141cd91521dac20484fb090a1ccc3a981a707de11f44df8a2d0df226e407185a9036e2d4c11b8b0d0861069e00880150bd6005c204876b0fce272c20d8a370e9e13ec2428b07146e16ac1e0413f946e1bcc16b8a330e660e243f38ae90a020e2c09f8957125a1f2c15b417794661f9c4268b1082b328dc20d8b070c361d145274145946628c420b8a371122106c0008a2d18fe27b437c85b5120205140f2817716a5035e008801506de17ac1848a2f1396005c000886b16f212140b88a8501ae04f420b81cd072228da06bc001002200542f58309145e272c5188485034e28b420d8a2f140627f420189570e1623f437c850d051e07345e788a90a3a1a3c4ff86a902aa035c0e7815910da0a820d3ca2d05a6106c00b86f9072a0fbc1d3876f044e069c51686f914621dac4548a0313fa) (ReplayFast.packedGroup 6 0xb2021ca2b116628c40b7835f0a6e04cc09b811508fa28a45da866d064e2494045821300f207f40858add0086047c137818d031200b201dca2b061228bc01d81390a8e04dc0998438807728ac1848a2f0076121c097827d03d500ee0b78a2b08fa0c24517835f0fd628c40918115027a07f417e810b15ba010c45a803b05962e74109844b04de06340c48a29064e00b408f413d946210641f0813d002a2494514413d9796312401a8c8901120c246648c3b06be150c61f815d0d4628c46a9841907c2151c09b8c851b46327c44081c91ace0aac5e385790d4228ec183870b07fa11f408a834705ba05bc7108a2b145e1fac1658b9d11122d646238709073e01e44578109145203545dd8db905920c140928dc1186a38d40e081a100aa2fac39c87510c5609245b582710caa04ea09cc5d1189504d660e815d0a8630fa097c309145e28ac09787eb061228bc39989c108fa0d7c38582cb080600042d98487116601fc259826b0a2604d43998b251512240c26a8492826b07043a880c70a42135441c884113321262097c5d1189500ee0fe811508fa00ea094c08b145101e651588b3145228c419a832706be0b740b78a2b08fa151c08a82cb176a0d1c10988890da6291403c8153023d048e2e88c4a823f0454518816f08fa0d7c56e81af0b7a12e401781c100c60a32084ca2f140a1ddc3ba84b3158103f60ef814b022e13fa07dc3b1168a1d442de8a0b036903d65ce885281db021c51540cb94660f344a1409581da28dc01a831501ea28b409385b9153e011c04a8d53146230cc1848cc9187e0bdc6448089187631744f88e2102de15e464f874f115238cc1348db901f61f9c03587011ace032c1b5836d1249032e27d8c3712861c2c24282a508f626146d18641019e03f435081c91476275c1038dc1188e166402c806501962d2207ecc3f040503ee18a80f5145a05bc04a8a31064e28cc429894306da249207ac39501db0254518826906be1064046859101f6042418a8095146203d404a8a31069603b451a83091992011c61f82f7006a3224044831506be13ec23e8c9d03862db462e809514622a7c07e86a100d636e46a98c3313e21c042ff8e211b460e144eb809f1c6a359c51d829908f211cc19a811f02460c9c6bd8b590d4a09fc0f18059019602ba091cc471b82081a08fc35f012a28c4134870a81eb0d7c27d847d090a2a7c1938a3310a6320c6278171010603d2084c31506be13ec23e8a2d090a2a7c3f380870d1903ee51983cd190503d65628a2a81db2a7c3f3831506be13ec23e8a2d090a0254518832704d2024422e805f190605c40be817b01ea020c09080fb05f5027e051856c812b0c541848cc9006a2a7c64480470ed6025451b8e3506be13ec242847d01da047c134827b04f209d448788d5014211045198da31c42117c44887010e66027c084411f806a2a7c18a8095146e1064076835f09f611f451684851c6a0c246648c890122011c266811f012a28dc1af8a9f062a03b427d847d090a02446418171010e03d208fca331b4601ac38085470e1604dc08f8bd51c42027c043868c823f33243b588a909f6121451b847d145a32745198da311221c0408f8d671b7238d43708c3f05ee3224044837f044e0a1c6a88437096a26e414188150c762db410180cf18ba1a842cd8a3b13ae311c6e08ccb09c2076c1c6411f9ace36e43708c3f05ee3224044837f1aa21b7c25a89b9050620545b680cf18ba166c4eb87330c76354451981ef140627f438088911b4628dc2e884fb08fa32745168485115236e471a876b0dc2332461f837b04a21f2410186a11476311c6e08ccb09c2076c2bd80a102e208441c487510de22e5419584ca813f32745168db9187e0bdc044837f038618ec51a8b6d18ba1ab406780fd0d420e144eb82071b8216345ef870f19c216cc5f7809f158903f631d8c3f040503ee174884f0ede1d4435840f5945a28ac562811e81db0d7c27d847d145a220c3f387ff0ff628cc46d8c8302e22d4204ac76b062a2a7c04888a90e9e025437780ed01ea01ac448812302de28b42a0884b01f503d60768a9f012a0c5451981e90646117402f822705ea03d442982871116249207ac95f0dde1dac21b80fd02de28b4279853b11b6021c07a41238e66257c3a780c5020a15b4499859d06ca31c2082c95f0876118c63940fd9286139c1b28123162103b604a85b9006a011c4af8e211b721dac3708315061233246448c3f10de1f9c3ff8a331b4a07a411380fd04d209ec13c8275086e07e40908bbb040a38cc38d822f0e5e03b207ec3150fce07a454f886f01fa0dac1b6892481fb089c3f38a3308ba257c3858449050e28b40fc853b1675025618a830906a6049c4308c7b145a05c40be80fd11061f9c09780db012a28aa07ec315024e28b402b8087145503ee3a781ef140627f43b588a909e627b429d854111b609ac16a8847066226c412d87c281df0c9c19180d081d328cc4248670818b27e427385c9146502ee01584b2814b05ac0524071905a075202aca331b461c041d5404780622c04514403d8cb6259a018c03d01fa28ac37e854d01f60c5c18480310e42011c07e8a2b007a00c42a6835f041628da023c521008e137c45786fd0a9a015426f85db12022fa424e40558cb22d9c4438be902e60d62023c41b139500c607e8a2b01f6)))) (q (q (ReplayFast.packedGroup 6 0x262c2ca402b802e0d7c20b8a2908b205bc07c8309145e28ac43e8a3300d61bf42e884ad003e00ec352847d142a00ac6f08bbb0e02368c2bc8db91992019422c816f061228bc51586fd0ba212b40218b9d100e018c4f188071456012c32d86bc809728cc56f8a2b0dfa1f8c4f1845900961af2031c063045203cc49240659c6a08fc0668bcb187e057462489a7191218e462e8bb9055a20340678c510e360de43718c5513ae2da42708a2b0f5e35440698dc116ae31ac03883bf0f3a2c141cc406380c628cc0308a9d176e29a444d88491096029a031c9e312e2199a025c35d07e619cc10a403b94620c9c35f402b861228bc5148091140a0c2c1618489007a197400f82550d7d006e0aa8562802f0c245178a29011a021c51586fd09be00ec20d8017155610e451882810b66006a00bc0911452021c4bf835f061228bc0488a29010e28ac01d80630dfa01944ca841b09be022c43e8a330fd6005c14080b90b2e121c42b88b3172e18044e58497023217e200bc309002e28a40438a2f012228ac37e887d06be1744021803b00c621c44bb82430dd601944ca898b12e6106c26f88e114661fac0b7847d009602b40158309145e28a40438a2b0dfa137c00d402b946209a4015811707621d44459863480cb005c1848a2f012228a40438a2b0ba2010c01d841b0dfa090c375887d14661fac0b7847d06be00f436785851322266c32e8065061228bc55582330175019602580638ee2257c528404b8ba228ac37e804b01be038c075859d035223ba025c97312ee106c2e88a2b0dfa137c4708b9701c2000c118811707722d142de81b5036202dc034811902d2159c4a887ad11d61ca440d4043933a268c367403b861228bc00b8a29010e28ac37e85d109be179c0d1887d14661fac01d8309145e005c514808714561bf42e884df10fa28cc2f381a30fd6266c5cb403b98c226545cb402d98a231bc38d8c89043e29745d7809d0c59006e5158309145e22cc14a801980fe2e3413540178076005c5148a9f115221f45198a0501221984518826902de11f401688a910fa28cc5148a9f140a02443308a3102de1ff4047835f08fa04940e08751003603b42e88327022a1064021806910fa28cc5148a9f024a22a450280910cc228c4193816f022a106423e835f01da012c04c81890031010e41c899b03e61ad407d801915b900b615d885a8037194c2778594803306345294017807610641af8a2910fa28cc03180150002004400b8279173a084421c89c10cf21d4445a80190886178c5158267005a28a454f85d110fa28cc3f58115083211f41af87f50b6607ac22b85210f6e20e44cc80648033018c00a801714522e7433c88b5002210e41af816f08fa19b422a803b04f208443a8888910fa28cc4e0823d0fd61064518873304ce272c00c871d1846028c592804311fe241447c8147093200ac52684c905c900661af847d14522a7c43e8a330fd61c2c2e88a3102de045420c87b7010a101c205834300ca266441c806900320f6400d81bd013206e4515406594522a7c519861f0e661fac33d81c51296254400c849b1072211c4f08b9501550066519816f028e2c8c00c809900c9018e036806304d20144165406380ea28c443e8a330fd605bc20c847d06be004c46585a70266168c1f4848d13821ccc4cc88c500c60bcc25e87b70ea2255453884050a6501d64928a2880db09b41658051811628a201dc16f08fa0d7c01d8a1506ae2ed416c856e807711f41af8cd9044e045420c847d06be28cc01d83091382028c5178125145201d40288a33061228bc5148125044e10641af8b25126a0ef403682870bc62ed41f640519462178c1348083173a2ed416c840900a2226203ac35f08fa106401d8a33061228bc04881250e9e278c3f5816f022a28ac4598a1d190201a44e9802d0086295c22986e9122e00aa031c47d06be07043df89351649010e0518b5c805b28c4134802c8077070403a8063042e091a016c7eb083211f41af8a2b0086015c016402b945600ac23e835f0fd600ec376802c80770c245158a2f0ba2279c3f58231013a2e5a016c1c10ea2025a015c35f179604d46248a2b1ace11f41848cc9145e327c1c08c0718ba1ab401d841b1722272c61f802d18a228a411884df0dfa1c6c4b98c6f13b62eec0dd8e35196e042c45d86e10b663784015830912d61fd403c402b9aa228ec1d48307016a12fc1e2802b18da1ae417186c30e122da42708829021232242bc86050a5e368c6dc830d184e31ac0ea410b94560c24517835f00762e4420d802d04621bf426f89db159e1dc43f58a3112d6121c5cb899b132a047424883590bc2151455b4109945e1bf435d89d1133a163c03f40b5945e28ac37e82310fea01e651787eb172e0a544cd899500fe0d62033c5e106d100b61af803b08362e441848a2f090e00b43f58309145e28ac20d835f0a6e27044e58b911176187c5148bb50da622d40b78133026e3214515847d06be183c26f815312da25dc4b9815715fa0704034875109d621042b58067032900b61af87eb145605bc23e804302520b2c5ce844b11661fac1af847d061228bc29b8137026610e409281c10ea209c43db854d14621a045148a05064e00b40fb81f3113e153c08489a31532136c05a8a710bd900b608a835f08fa2d14459816f15ba047c07d818d0312) (q (ReplayFast.packedGroup 6 0xa746e0805480db359c1848cc9187e0bdc0448269146e0aec5e1863918ba36e41668da314661c0435180cf0e36314471a8e21145a327c2bc88810a6a1a844eb839f0552087c2c6829d1b82076c02acbeb040e20b47218e4506a20dcc03e824907a21ce40b38c3500a9019e4b989ed0c5101964b985d10e9e09c43018c4b09be197c0c987310fa61bdc48589eb127a08aa02bca330e02368c6b38a2b179a31bc10f858d053a37041cd820706a238cc1b982c700fa059c3838c3500aa0e4a026c0871455012e17b8089187618e402b8252805701b451b8067061228bc0158031028601d2015c09300ce0c2451785d100ca01c40368a3700b6250c519802b0fda1fa43f783710bc601cc21f402b80ce019422c895f128628cc3998e2119120c2451785d100e201b451b805b1b72117c134832700561df43c88789113a12ec3a3804d109a141c0258bb7087e0b5c03b81ed0bea165c1678087145501de3c4877d04d20d8c14082cf04d628ac26e82890f7a0faa026c4bb0e82257c5098733149e065413989b503da1b9426b841b12ee25b427b83eb076a0a2c5db86d1015e15dc515402b812203a41848a2f0ba228cc3998a11032a293c2ab8e35146e016c664804d12ee021c515897f0056137c0638a2d08320582026c6eb0dca28cc423884b1bc21c046d18c3f05ee02245dd8c0d0c721a8c067878318ba1c6c5ca804d094a25b4414823b09ae124c1a8883306e601f43838beb16d2275c1c2820f0dfa021c535407580ea02444bf4075945a02cc2144073890a0c0a038c45f061228bc048894314661f9c44881ef01ae03a44fe8a0305c2040a036c989010e28aa033c36b06da2492032c4470882016c0328973146e11f4516893f00c501961668a3305b612141848a2f0ba209a402c8a370e9e155442184d7080a16ac5834063812225fa02dc8b30be101661668a3305b612141848a2f08fa0aec5168ac9013a26e2025c485107d01163f08c07187617a404480351911010e01f8a391462086c1938221014a249201ec17f0c5e087a00dca2d1456146400d86908007000c51c403b9b721c046224039843a0612017ca2b16f628b200fc0c105e90026518895f0011005e45a88a90da5000e00180871451000e048800312fe28b2004c4c9096d000e0018309145e024400485d1005e021c51440099452021c51588b3000628dc1848a2f003e01ac01c87eb0122005c1848003146e28bc048801f125e24b403580390fd6002200bca37118a308c1c3884b12d200265178a2b0012005c6118871108e0ed45ca89fb0b4900be51586fd146e25cc46289e312621aba00fca29000628dc4628309145e02444f1801f0ba222944b98931010e00ae51586fd0f0d007e514802f145228cc19182cd114a00ac0f482270612017c22e82f5000628dc00f8a2f01220a5401d801710e100ee004874f118a257c2d984570b2e02a4476898f137624b43898926803f28c451982cd1452017c191845d05ea007c13480f5063201dc0288a29006a0cd4134845d02de0b3401485eb0896113c23d819d08261932017c087145500ae5148a33059a0d5c06d89248053003c0088924803f1ff40018a3713c60c245178a05145223140488125047228cc191805f102e1cac2598029000e28a4519805f08ba0c8c16682f5102e01cc113874f02de07644c988db003e15d435a8045057a2c42014c0871455007e2dd805a802f175c2ec8456800f041c514400382de11f41af800319b228ca001c7eb002e00ac1848a2f06be1744190806b00761bf40258003005e278c4268a1d0f6a1572001c309005628bc00b82750ba200ec0258003010e28a2001cbcb0dfa0d7c19089c1005228a40018285000e0c240158a2f002e174401d804b0dfa0d7c1908a29117a12342d1815f1529001e5188327037e016419a800703da007c36a845108661a74474822306720cdc11383a5149e0ac42fc80c917ed001e1218a28800711f41af806319b20c24517801700560d7c19085d113821fac514841708fa187c39987f5007a23ac0e2810d0006101418d88bf1136010c59189511296053c0a480070cca127c45b8b9a80c70c2451785d10096018c43e8da280c700ac7108de1002e09d451487011b72354c5188c3306123324517806b0bd23144577803f191218e462e89f1019e1e0c1938e3517761c6c1af832108fa018c11383a50e622b5461f8c5b021a0ab4414865705f216744eb862d16d20de45f5817f1b822d5c39c8e470cfa04ea031ca29061228bc00b86fd00560d7c19085d113821fac20b847d11d607140868003080a010c591851b15ca266c4ca8c608097233c01e404388fa1c341dd8241124900f65178043119a01fa01dca29010e28aa014ca2900960c54014835f08fa112c1848a2f002e28a443e8a3300d600ac4e087eb064209d42e88a050122105c37e877b0912010c01e899b0cba021c60f8a1d005e00ec26c84d30d2a2adc5fd859d0e7a23aa025c087145500ee37e86110132045c0338ace805f270407f87e3049d00a61848a2f002e28a443e8a330fd600ac1af832104ea17445028091082e133c3bd8043007a2ce44cd865d01a200bc07780031382307c12a8ad5044e09340e280af080a0c441228028805728a4043801709a228ac1848a2f00561924373809116f900ae0488309145e28ac37e802b1322) (ReplayFast.packedGroup 6 0x2042a38e32813f2fac383807c810304244af85b91c421d3c6dc802b1aa21b840818a29012a37841848cc9006a3224136827b121e09d46b3810d01020a0400980ad04d628cc6d187ed0e661c0425e8bbb0fc202241bb84b5102a033c3c1810118ba166c4eb8b69073602bc3838beb1c66027c46584050b460bc4087408190ae02045eb8a2a821f058c13985171079040664487e1011228a4022863900a60402086c27b04f209b451488c70fba28cc056892482170e5c057402b821228a406b8051020e28ac04685eb018201ac015816f0dda28b2084ca2901ae28c40288107145602342f580c100d600c40b786ed1459041e0438a28820728a40818087145501de0438a28806f00d4514803700ee28b41aa8c4f04be2f94579410381ae16cc06b8277145228c402885eb018201ac018816f0dda28b2056c013059a11740bd805c812728e40498a2880fb01f405640af80fa02ba07ec31d007d03ee296803e81f3021c51440f5810e28a2079c08f13a100c60188a288103020451440f1831e00fa077c727007d03b650d803e800705bc0018c3681b7023c51e409b813600fa05fc0bf007d035e54f8a2881a7069401f40d183560eea065ca29010e02444bf40c998a21a1c0b2407d80fa0dca047c08f145100fe01f8a2880fb000c03e4031800600c2029c00300a5031e00181c68057000c0154071800601c2060c0030195025600180948177000c09340b98006098a05bc003040d02d600181808167000c08d40af80060d42056c003065902ae00183f48153000c09040a780060d9a050c003088902760018c388133000c540409780062352042c003014101e60018c7680ef000c078407580062ae2039c003128501b6001844c80d3000c0bc406780060c92032c0030891018e001848a80bb000c5ba4059800621aa02bc00309f5015600184468083000c215403184d20c245178041006210040198055146e0d7c22185d100ae1be402c835f00a209a4008863680b301640f389cd08120ad407e40598bc6018a02bc055146e0d7c0208a2d08522e0416b892480ab015451680410056016c02b805900ba01941b5892480cb0104015805b00ae0164134812b08020f8a02ec36d021d01665158401064e09a4019829112e6137c3ea8309145e28ac37e85d101221e1a02bc309145e00c40f885e280ab0c245178041006201440158053145607c42f140538dda28cc4a180290bd5013626d8b5300362b141394041805600fc6448c3f05ee02246a98269064e0c246648a2f0082071c710804d012a378402885e3063228ac5e58091011a22d40ae85eb019618e43518943087e31746d184851b721c04067878300aa1bb4292851f146e06cc43b8a3f0856014a02aca2d193e208c4408b690392275a026c02b061228bc2e88041038e38846dc805b009a0d7c5408c83085610fc22f8a33145a121404e86f900aa1d3c051881101fe2c7202ac0550e8e1d0402b80dd13721c543f685e30605015e6d1803f191230fc17b8089178618e41848cc90d4628cc38080cf145e1be404e8d531ace31745e3871b18a2319c1398c5513ae0e7c2bf85710366378404880870a7901565198469010e28aa026c05b005600fc02081c71c423224026836b06da2492026cd531ace0c246648c3f05ee2f0c1ca8c9f110228b42bc86a1147628dc2dc89730e9e38cc6dc80890c7231743518c51128610fc5198da3090a1c040ff8535160e033c6f089d70b561f9c10389f909f101061348309145e0b6c1668a3300b6010422c83f706a62f544b5844711fa106c2428059146e1d3c42189f91092180c0438a2a80830b34519870100b636e46d182db005600fc6448c3f05ee02246a98269061233245178e2100aa38841668a330e02016c6dc8da305b630fc015803f1912354c6198d6704d20c246648a2f0b72012c62e8bc7009a0f1c0678041012a0aec6f08e330f0620a41a8837300fa1c1c5f58b6913ae31540cb81d30d421c6c1ca8c9f040501066b38c3f009631745e3874f1c4228cc3808db91b4631440208783073e37844eb8c55032e074c1568535179a2d0464f40418ba21c6c6288d67187e012c62e85b91c4236e46d18a3300ae25cc2e88c510e9e1c046dc8c3f01be038c07581c31266167404e82ff0b5619bc18782ed145a327c5d88a2b179a297c0208535086a0ab403489d717be01742c6829d03b638cc0b183ad0b21015e0328bcd055a019c1258056809b00ac6a98d670612332401f8c89187e0b6c0258c5d178e38841668a330e0236e46d18c3304d228bc6be8815019e31544eb839f00da013404a82bb1bc238cc0c1404d8ba225cc337804c80db0b3451982db0e9e016c026827118e613544b987ba80ab28dc71a82bb18a22f0c38d86390d463174067806d013a2ebc02a8309145e09a451b82bb00da1be41668a3300b60b6c04e80731c4236e41668da314661c0461f82f701122f0c31c830919921a8c0678d6718ba2f1c62a89d7073e01d40a0818080ab327444080771ace30fc17b8089178618e462e8bc71b4628cc38086a3019e1c6c62880dd0b0231544eb857f069a15c451d8055188e2f7c6e08ad9100a081a03bca3f0a6a1a844eb805517be0aa438740758e3630fc17b8bc318a233242bf857080e735f42c08405137226c42a08689087a1c6202ac39f14661c046d18d670b1a))) (q (q (ReplayFast.packedGroup 6 0x30c2010c48f0819007e51586fd01e22c2c05e40098fc61182002c309145e28a40028a3706be17440438019012225fa002c00912e61d3c514805b003628cc0028309145e021c515801d0fd209c4301401d92e628ac45986fd09be119c03f8a430d5d005e6a883091992314400584b513e238846d18de10092030c17c8db9011d00260068a3706be106400b800904f209ec487826914620134514801f0e6600b40118ae900ba28dc20c8021003a232c08881330b460ecc2548692804728a401a801f001a28dc1af8419002e00241348a3104f61ccc010801d18b635441368c9d145a014c6b38db91c6a006c6d18c89005e378401182df0b0e0c246648bb5081212a41688c3f086e0bdc5fe808906ea2db444082af18ba1a8406780b2809b0d7c2d38409010900b60068a3706be106400b800904f228a401682d1124900b65148035003e003451b835f0832005c004826914621ccc0378e431aa2243c1368c9d145a014c6b38db91c6a006c6d18c89005e378400e802305be161c1848cc9187e00b421b82f717fa02241ba8b6d11020abc62e86a1019e02ca00bc46d00de1b22004c00d146e0aec0068a3708320d7c514801f005e0c245178057090a016400b8591145a001437d832f009a28b42348751065e1bec2928a3700420074193832914621ccc2d9800916a611ac11b80d107aa0f3c1e1859702ea195a026c9230122147c0268a4080b3041c51540539452007c184806b145d00be51480950906014c51b835f061228bc2e8809112fe00ba029c309145e28a4002808706810146518873312be22443f38309145e006c454874f12e6014c3b58251071203144e781050a721f2453b40379b8202da017c019010e28a2016c95f064200c45184019812228ac26f8309145e1bf4516847d003228e44b9800d0c26246c1848a2f14562eb400d8a3300ae0b6c05e8b96803338d45e58c491456137c1848a2f0dfa28b423e8c9f0036368c5198cc9145202340288a29011a28ac26f8309145e1bf45168a39003222cc2e3802e80331b84514808d1c6a2f2c62483811456137c1848a2f0dfa28b423e8c9f0036368c5198cc9191215e4033816f00ea015c0448b6d0156388416d81411b723174140811317021c0445983a1187e171c2b381870e3613040ae8bbb0a42130c00c80491516062c3a3880d0b7e21440678c51005a2d143c186e3019a065c132803680a328c46a9803f186632242bc816f00ea029c02b808916da027471081411b7231740898701116627c42e38567019e06bc2618783037e062c40288251052054c60e804905f2275c5b48beb0e0e01f2017c09304ea105c4cf847d003628cc1848a2f09a2026c07780db087609cc20281710e821cb43af80ab1665006e51c8013861228bc5148013012a00bc518876b0036021c514401b9456137c00d8091059a202c12c8a2c803728dc4b983410e861f1c5e4401380ee28ac1668a2900520c8c1848a2f08ba017c0568059090a004c514802900b21214006801b02de027a00dc973061228bc2338a2d0b6a1b6c60080010e92025c0548552802728dc4058099145a05c40be86fb0e22149456286790122147c00d827310ee1d04009402f859a28a4134802f146e01440178a37001a25cc22e82cd072a28b40b7806509ce0d9407a8931068101464ec809f00a200a4369817102de17ac06088b501ad00be514845d059a0c24405835f013228b40b886f90e2229bc2e880f313e6024407c802e81e72764048897e81af28ac51685250df60a4c14f89ed11421d2c3a28ac500fe2eac11640c783222a0c0cd405d80ba097a061c2f901ed01e62048078817328ac37e84df08ce22cc2d98018814f05bc05382d9013102c645a8292811f1e0c4eb8b6900d1020e4598081810e28aa034ce33146e38842dc800e80a728c43b587330161012e0478a2f0dfa01fc0794019803228aa024ca2d193e077200fca3300be11741668323003d011639a8716807305bc0e54037988e02e2015c1ed03c22df2009c58305e9003e414810a801b28a4006800f018e0b6416b80131452003c00680c705b2014c5158bb506a611fc015808312e600da015c00d006a003c063847f1c660d4c0348da31466042437080d700d6359c015830919923224514809505b2014c16d8de1187e012c62e8bbb1b721c046a88c89179a31240448377096a20540678a2b01860a5c05985b8802728b4046816c801f0034514817b02de28b400786ed010e28aa007ca2914660c8c1668039124900363a78a29012a035c040800d02e205bc5418a2d13da0434519832300be0b3418c804905ea248c0488a2b0a3e2b142c1400d8212040c1848cc9006a035c04f8a3315e200345dd8c5d008a040429d8bbc801b003c040810912be1d3c0818a290e662bc40098e3306be043c7198081001a0044165410f881202ac00b8ae9145a2e841a74013945202546f08e2102121b840158d51006a035c0358d67178e36e43808309199232243f0808906ee12d440a86dd0f0616e441487010b7238846dc8de100ba004c6d1859b13ae2da4085410d94521bb40438a2a813f28a4045801280bb022c514401394520b3422e802900b9003e2dc8e211b7200ac51480951bc200d406b8c890026003c0568a331b4601ac380859b1776275c3f0810116d202241bb86ad019e1e0c1cd809f0266) (ReplayFast.packedGroup 6 0x182c1398015014603fa012c4d9124100861848cc9000230fc17b8007001e314438d859315de28bc00f82db059a000c2ea86fd0fc60014644863918ba00b46d18a33002236e45148067141e004c00a860a800b28cc1be80ed0009007e0168a29003e00a404585eb08ba019200fc02d017628cc6d18007001e31440008c3f05ee1c6c2c986d7061233245778a29046a2f2c63781d718ba28bc6dc802d01a632240b785710082016a002c0bf114e03f2000c003145204b4000836b124900060108001005a000c4e6806508be001c007827516160c245178a29046a28ac37e86d3116a29e400885d502de027c05d8a33074a007c5ed802f0612000c2ea8275000e003c51489cd046a1b4c45a8b0b005a019422f8021000202ec0b7809f1466007c02b8485026204b40558a2b000a009446482090a2a000c4e6802d0176001c0b78131025a02ac0078309145208d45e58cc9006d009618480030baa09d4003800f1452273411a86d3116a2c2c016806508be008400080bb02de027c519801f00ae1214098812d015628ac5e580051992009c3f6852108e2009428a8034804f001c0078309145e28a400189cd046a28ac13a8b0b0baa008400086d3116a00b4032845f017605bc04f8a33003e3224098812d01562f2c60e8cc904d6328c013402f94620c9c01985c50522024414c829b017a101440c859116ca146c0174037804a00d65dd80c8804f0124012401f945e28ac37e848f00fe007c335867509950086001812d124a28a200fc01f1456123c01f873306fa10340108b8509b2287c0728c730f161de448f4011805a05bc04f8a330022034c0168003009e28a405d82d712490046644800704ea00b40b7809f1466003c00185d5061233245178a2900220d9405188c9118e009c001804f14520b5c492402781761b4c11a8057116a28ac5e584850dfa01fc60e8025009216d41598b5301620cec1ea8697120e285c2514025861233246448007001e31441a28c1d0c723174005802d02de027c5198da31b7228bc02d8a28803b0bdc2c98cc90afe15c200acc51001617cc4f6804900b50046003800f005a05bc04f8a330006013c2d18309145e28a40128015000200441b582d700f22ba411a83d700390096001804f124a28a2007c02d061228bc0358a3302de027a003c02d145205bc003807306da0dac492400780060c245178a3300d6001c22f800f004e00b40b7802500aa1b040504025805a0c2439a80030baa28bc37e87e3115a1f9c26f8b82802703ac2ce82ee801f28a40438a2a800f0c5400780130b72388451987011b4636e40038c89008e30fc17b8089061233240018a2f00d62f0c5dc863918ba354c4f880cf0e363144016816f0baa28a402080871c6628ac5e582ad18de0be401e89d7006d004e0038a2914620cd4193802d02de09d4001800506a6116403180bb00da088413083f708f6029401c83eb0812078c021802500f5003e0018309145e00b402385d5001e0c5405d400f9466224415f87e70e66257c1c4896501d228445c28847032a167437586e5172a0e0c2024003800628dc0078547000628dc1af802d08fa003c02b82d705b201d4033845f002628cc0b7837103821d443db8a2904da09a413d8a311132020c040845b0e662ca425e8682801f28a40438003146e00b4025895f002628cc1848a2f008a1bf41af847d00ae0b64033845f02de003c0298b8110ae0c245178a290ab2056a007c035191201346f08003146e00b403a804b00260114710806708be05bc71a8db91696003a029c0e101ba037c37e80e70ba2179c2d1841b15fe215c29b400f8612332462883451796307431c8c5d145e1bf41af8a33005a0dc43808da300620abc2cd88b309be033c4eb81570f062da4556800e809b012c0018a3706be00b423e805700ce05bc1848a2f008e0c4c2ac85d100e1012e0018a37005a05bc5188b4b006101165148087145500d60018a371696024a017c549069d000e001836d14520dac4924003805a28a4001816f006228c44c480871455008e2dc83a3015e1c1c1c9802318d5000e04880031456021c514400384ea14dc2ac873707c6004c017800304ea0f8c1848a2f0dfa00bc39b8013146600d42e883f901de026c37380db080a191402286450dce00fc1ee8669090a12842af804c808b19ac51980ef080a00fc25085fb098e188c313804b07aa157c07d89dd13d61992001ca331b46106c210805318a23224005802d00060c24517841d082236e46648a29008a01742e886fd061e1f8c6288345187618e429d8ca313da0bac02c8c1c80bb317402d805d187e0ffc20080d51462017c4f685e90091017e2108309145e174420d86fd061e1f8c2028a290abe017c16d82350171017e51785d10dfa0c3c3f18c891992289c5dd85e9019201245e5856505d5017617b8bc3145e174437e830f0fc6332402482ad0a76328c4f6805905d5016e38082e7101a033c02d404594660c2451785d10dfa0c3c3f18405115a0afc3f38735008a289c398848513ba015422f8b7309e2224c447890b1635016e71087011bc21e0c0348b6913ae0be46a9808715e202e202ccbd11795014e1848a2f0dfa17442f98b210fc60cfa026c4c7081900d600980d3146500be0b7802d945a28a40488ccc804738cc03a8e208043123c51586fd004201fc26c801f0602)) (q (ReplayFast.packedGroup 4 0x1c040188a3100060d4c1af8a37001a31444c48395068a2f3461d8c1d18ba014400b4003800200b40b78031146228a40018989010e28aa001c001005a024c0b7803114621b846a8801b14661c046d18c891b72000c2ea8309199228dc0338075008238845da89cd18a230fc03882c100161c6c17b8de105ce0f1c5e1857f019e15c43c180b48003000c0008a3706be1754514808701960062000ca290042007c1668a3305b60004008800f000617540168309199228bc51486fd0fc600146448579002a15140038bdf069a327c4f684250ca2141430580610056004c0634007803e0b346d18a330e0236e41848cc9000230fc17b8007001e314438d859315de28bc16d80030baa1bf43f18005191218e462e8bb9002a007440680cf1bc2002422c8e210f06036451486e3032e275c5b48023007605fc6a980870171008e011802c8043021c5154009803e0b345198309001e28bc16d80030baa1bf401080e301ca22cc00440158612003c517801f05b60b3400185d50dfa28cc00a80e301ca22cc0044015861228bc000801f05b60b3400185d5000e003c37e87e3000a32246d18a33187e0bdc628871b0b26004413a802d199228a444a801508b217cc50780130c150056010845f085e005433783010b3a1dc4012401598a22bbc31c8c5d1b72) (ReplayFast.packedGroup 0 0xa390612332401680010126006c6448a3302de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x420008080000000a0001000000004080000084000000020000008000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x420008080000000a0001000000004080000084000000020000008000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x420008080000000a0001000000004080000084000000020000008000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [27, 53, 86, 91, 115, 122, 156, 173, 175, 207, 215, 229, 234] 0x420008080000000a0001000000004080000084000000020000008000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ false
    have hv : Q7.OrbitH7.ext p d 13 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
