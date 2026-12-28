import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1ba1742d84d) (leaf 0x139842))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0xb5563234)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x2023e47a8e9)) (.fork (leaf 0x19623c45883) (leaf 0x148860))) (.fork (.fork (leaf 0xda14426845) (leaf 0xed5d3254)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd4da2246)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x15a29416825)) (.fork (leaf 0x1b627c4d88b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x107607262)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x11f88e)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2102202402803004)) (.fork (leaf 0x16625449883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xfbdf03de)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1021e43a869) (leaf 0x146685286))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12781e)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be35c4f897)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x13583a)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(inc h 1 4 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2023846e8d1)) (.fork (leaf 0xbe16c2781f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x11d80a)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x20238460881)) (.fork (leaf 0x15e27c4788b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf4de2258)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3946686d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14167b284))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xdbdb035e)) (leaf 0x3783f0600bd1682b04e03c))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xda1ac2684b)) (.fork (leaf 0x1c22844f899) (leaf 0x2b7))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x10d613266)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ee39c63867)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xcd593242)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16e27c4b893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x101dfc260)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x20220438841) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe6dc6250)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1a233c668cb)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x11862926c)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 12 4 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 29 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1742681d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb956b236)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x19a2b44888d) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xf0dda256)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1f23a472869)) (.fork (leaf 0x1021c434851) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd85a9248)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1622bc1882f)) (.fork (leaf 0x13e26c4b88f) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x10a60d264)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xf21a433829) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x120890)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x14620c11803)) (.fork (leaf 0x1aa2d44a893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xfedf63ea)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f23d4798d5)) (.fork (leaf 0xf61cc2d83b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe3dc037e)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x17a2ec5a8b3)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x11562326a)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 11 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 22 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021842c821) (leaf 0x12be50278))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x11e88c)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x5702e)) (.fork (leaf 0x14224447889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf8dea25a)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fe3bc738af)) (.fork (leaf 0xf21dc2b837) (leaf 0x1438d6))) (.fork (.fork (leaf 0x102145) (leaf 0x12689c)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023e440879)) (leaf 0x1101a1)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x10fe18268)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x13866927e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xd159b244)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1422644b889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x103e003fe)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15224444809) (leaf 0x15069928c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe95cb252)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0xb155b2b4)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x11c63126e)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(bitC h 15 1 1 (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 27 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xba1542681d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x11b806)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023f4768bd)) (.fork (leaf 0x15a2444688b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xeedd63aa)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e23a4728c9)) (.fork (leaf 0xde19c2782f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x10413f) (leaf 0xd65a5348)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xda1ac1682b)) (.fork (leaf 0x17626c4581b) (leaf 0x185703604))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x10960b264)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ce19c31847) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xc758730c)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1a626c49883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x12f82e)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xfa1ec3585b) (leaf 0x148689288))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xe2dbe37a)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de39c578a7)) (leaf 0x3482d0560a814a28842024)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x11462126a)) (leaf 0x1181d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 28 5 (by decide))⟩,(bitC h 43 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ce394718c3)) (.fork (leaf 0x10aa13) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xc05792f0)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x87)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14b866))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12d8aa)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1121ed)) (.fork (leaf 0xfa1d42a835) (leaf 0x14267d284))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xdcdb2362)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0xb215c2a853)) (.fork (leaf 0x14227c48821) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x10e615266)) (leaf 0x1b235c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfa1b43582d) (leaf 0x13766727e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xcf597242)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xba1540e815)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x102dfe3fa)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14624c41803) (leaf 0x14685c))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe7dc8250)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1d239c728e3)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x11a62d26e)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 4 5 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be33c4f85f)) (.fork (leaf 0xc217c2b81f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xbc5712e0)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023f478881)) (.fork (leaf 0x19e2444788b) (leaf 0x14a864))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x12c828)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1e61dc39863) (leaf 0x13f677282))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x12581a)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xba15426845)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x1338b6)) (leaf 0x1aa34c62855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ce38c53867)) (.fork (leaf 0xf61b435863) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xcb58f240)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x15222414809)) (.fork (leaf 0x117195) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xffdf83ee)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1021f43d875) (leaf 0x1458da))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1288a0)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba354668c5)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x116e2626c)) (leaf 0x1be36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(prev h 3 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xd619c31843) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xc3d802fe)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x6a054)) (.fork (leaf 0x16228448889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc214427849) (leaf 0xfadee25c)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0xee19c2b837) (leaf 0x145683286))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xdfdb824c)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x17e2bc4f88f)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x11161b268)) (leaf 0x1c23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d239c728a9)) (.fork (leaf 0xe21bc3582f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd2d9e33a)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1b22844c889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x105e04262)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x112a23)) (.fork (leaf 0x1922a444809) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xeb5cf252)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xb355f2bc)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11e635270)) (leaf 0x10e1dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 21 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 31 4 (by decide))⟩,(bitC h 45 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c237c6789f)) (.fork (leaf 0xc21742a81d) (leaf 0x12163b272))) (.fork (.fork (leaf 0xea0d412815) (leaf 0xb6565234)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x110a1f)) (.fork (leaf 0x1962ac45883) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xee5d5254)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d239c64869)) (.fork (leaf 0xde1ac2782f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xd5da4246)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xee19c1b827)) (.fork (leaf 0x1b62ec4d893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1328b4)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x10a163) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xc6d8623e)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2402803004003004)) (.fork (leaf 0x1a625c49883) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xfcdf225c)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1021e42c839) (leaf 0x144858))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xe25bd24e)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1da394568a5)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x113e2026a)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 14 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1be17c2b84f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xbf57723a)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x85)) (.fork (leaf 0x13e23c4580f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf5de4258)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ea1d439835) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xdc5b1360)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1822844f891) (leaf 0x2bb))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x10de14266)) (leaf 0x1be3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xe21b43582d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xce595242)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xde13c1780f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x151872))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1025fd3f8)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14622c41803) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe75c7250)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea3cc6a8d3)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x13783e)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 4 3 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xc217c2d84f) (leaf 0x125643274))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xba56d236)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2023fc78881)) (.fork (leaf 0x13e2444788b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xf1ddc256)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1d239454869)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13e675282))) (.fork (.fork (leaf 0xa611421803) (leaf 0xd95ab248)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1722dc1c837)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1578fe))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x10ae0e264)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d239c53867)) (.fork (leaf 0x107169) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xca58d240)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x12222408809)) (.fork (leaf 0x10e195) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xff5f73ec)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x102a03) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe45c1380)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x17e2ec5b8b3)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x13683c)) (leaf 0x1be36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 2 7 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 22 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e639c718a3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xc357f23c)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x6604c)) (.fork (leaf 0x16224446889) (leaf 0x14c868))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12e82c)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1de39c6786f)) (.fork (leaf 0xee1cc2b837) (leaf 0x144e82286))) (.fork (.fork (leaf 0x107145) (leaf 0xdf5b724c)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023fc4087f)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x110619430)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x10616d) (leaf 0x140850))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xd1d9c336)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x4207c0e81b)) (.fork (leaf 0x1b22644a889) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1318b2)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15226444809) (leaf 0x14785e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xea5cd252)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0xb255d2b8)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1388c0)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfa1742a81d) (leaf 0x12363f272))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb8569236)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19a2b44688b) (leaf 0x149862))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12b8a6)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e23a472869)) (.fork (leaf 0x1021c436851) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x124898)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xf61ac1d82b)) (.fork (leaf 0x14227c4d897) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x109e0c264)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de3a473867)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xc8589310)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x11620c05803)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xfe5f525e)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfe1ec3583b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xe35bf37c)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x17a2ec568ab)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x114e2226a)) (leaf 0x1ba36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 22 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 14 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 28 6 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ce39471863)) (.fork (leaf 0x1021842e859) (leaf 0x13c848))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xc157b2f4)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x4f01e)) (.fork (leaf 0x19e27c4780f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf7de825a)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e23bc678af)) (.fork (leaf 0x103175) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xdd5b3364)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xf61cc35863)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x134838)) (leaf 0x1ae34c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1da1b43584d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x122894)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x110197) (leaf 0x1528f4))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1035ff3fc)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x18628c41803) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x129822)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee3cc738e3)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x11b62f26e)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 4 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023846f8d1)) (.fork (leaf 0xfe17c2d857) (leaf 0x126e46274))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xbd5732e4)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023e460881)) (.fork (leaf 0x19e27c4888f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xf3de0258)) (leaf 0x1ba344668cb)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1e61cc31853) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xdb5af24a)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0xde19c27847)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x2b3))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x10ce12266)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ee3bc73867)) (.fork (leaf 0xf61bc3582b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x121812)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e27c4c897) (leaf 0x150870))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x130830)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3cc72875)) (.fork (leaf 0x2022043c841) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe65c5250)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3946a8c5)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x11762744c)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xe61ac31843) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xc4d82302)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x7506a)) (.fork (leaf 0x1a22c448889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xfb5ef3dc)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x106a0b) (leaf 0x145e84286))) (.fork (.fork (leaf 0xce12423843) (leaf 0xe05b9370)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de33c5788f)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x111e1c268)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e23a4738c9)) (.fork (leaf 0xde1ac3384f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x123896)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x14227c1081f)) (.fork (leaf 0x1b627c4d893) (leaf 0x1548f8))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x106605262)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x13623445883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12a8a4)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xb4561234)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11f637270)) (leaf 0x1181dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 13 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 31 6 (by decide))⟩,(bitC h 45 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0xb5d64234)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x10ea1b)) (.fork (leaf 0x19626c45883) (leaf 0x1488e0))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xeddd4254)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f23a473869)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xd55a3246)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x10760740c)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x101163) (leaf 0x13065927a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xc658523e)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x610a212422843084)) (.fork (leaf 0x16625c49883) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xe214427811) (leaf 0xfc5f13e0)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021e43a859) (leaf 0x146685508))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x12789e)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x17e2ec4f89b)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x11361f26a)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(inc h 1 5 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2023846e8a1)) (.fork (leaf 0xbe15c2781f) (leaf 0x128649276))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x11d88a)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x5)) (.fork (leaf 0x19e27c4788b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xf55e3258)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da3945686d)) (.fork (leaf 0xea1cc2a835) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xdc5b124a)) (leaf 0x1171bd))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xde1ac2784b)) (.fork (leaf 0x14227c4c821) (leaf 0x2b9))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x10d613424)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee39c53867)) (.fork (leaf 0xe21b43584d) (leaf 0x13666527e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xcdd94242)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1025fd260)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x12622c41803) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe6dc638a)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ba36c6a8d3)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x118e2a26c)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 12 5 (by decide))⟩,(bitC h 29 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1be35c6789f)) (.fork (leaf 0xc217c2d857) (leaf 0x124e42274))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb9d6c236)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19a2b44680d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf15db256)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d239464869)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xd8daa248)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x720dc1a833)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15787e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x10a60d418)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee3a473867)) (.fork (leaf 0x2d03a03c0700d219832048) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xc9d8c240)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x18620c21803)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe214426811) (leaf 0xff5f725e)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1f23d4798b5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14968b514))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe45c124e)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x115623444)) (leaf 0x1be36c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 52 [51, 50, 56, 60, 36, 116] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 22 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e639c718c3)) (.fork (leaf 0x10218428821) (leaf 0x12c651278))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xc2d7e23c)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x5d03a)) (.fork (leaf 0x1a224447889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf95eb25a)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de39c678af)) (.fork (leaf 0xee1cc33857) (leaf 0x144681286))) (.fork (.fork (leaf 0x105145) (leaf 0xdedb624c)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023f44087d)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x110619268)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x10216d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xd1d9c244)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xee15c1b817)) (.fork (leaf 0x1722644b889) (leaf 0x153876))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x131832)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19224444809) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe9dcc252)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0xb1d5c2b6)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x138840)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 5 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 20 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 9 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ba1742a84d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb7d68236)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x2023f46e8bd)) (.fork (leaf 0x19a2444688b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12b826)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e23a4728a9)) (.fork (leaf 0x108a0f) (leaf 0x141852))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x124818)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xde1ac1782b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x15687c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x10960b414)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ce1dc33847) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xc7d8830e)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1a62cc49883) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe214426849) (leaf 0x12f8ae)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfe1ec3585b) (leaf 0x148689510))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xe35bf24e)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1622bc568ab)) (leaf 0x1111a5)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x114621440)) (leaf 0x1be3746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(bitC h 17 1 2 (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 28 5 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021842f85d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xc0d7a2f2)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x4e01c)) (.fork (leaf 0x15e27c4780f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xf75e725a)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e23bc738cf)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xdd5b324a)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x20238440861)) (.fork (leaf 0x1822844f821) (leaf 0x63e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x10e615428)) (leaf 0x1be35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xda1ac2682d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x122814)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xea1541a815)) (.fork (leaf 0x10d197) (leaf 0x152874))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1035ff260)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x18624c41803) (leaf 0x1468dc))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe7dc838e)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3cc728e3)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x11ae2e26e)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 4 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(finish h)⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023846f8dd)) (.fork (leaf 0xbe16c2b84f) (leaf 0x126645274))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xbcd722e2)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023e478881)) (.fork (leaf 0x15e27c4888f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x12c8a8)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1e61ec39853) (leaf 0x142854))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x12589a)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xbe15c27847)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x10c611266)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xf61b43582b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xcbd9031e)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x19222424809)) (.fork (leaf 0x13e2644b893) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1005f93f0)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021fc3d83f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe5dc4250)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1da394668c5)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x11762726c)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(prev h 3 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xd619c31823) (leaf 0x13d84a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xc4581300)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x72064)) (.fork (leaf 0x1a228448889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe214427849) (leaf 0xfb5ef25c)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x145683504))) (.fork (.fork (leaf 0xae12423843) (leaf 0xe05b924c)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be33c4f88f)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x11161b434)) (leaf 0x1f23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d239c72869)) (.fork (leaf 0xe21bc3384f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x123816)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xf616c1d81b)) (.fork (leaf 0x17627c4d893) (leaf 0x154878))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x105e04406)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x11e23445883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12a824)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x11a804)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x11ee36270)) (leaf 0x10f1dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 31 5 (by decide))⟩,(bitC h 45 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xc21742681d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0xb6d66234)) (leaf 0x1622b45282d))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x2023f47a8bd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xee5d53a8)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d239c54869)) (.fork (leaf 0x1de1bc3584f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0xd5da4346)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x620bc1682b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x108e0a264)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ce1a433863) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xc758723e)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x640a813024043084)) (.fork (leaf 0x16626c49883) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xfcdf23e2)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1448d8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe2dbe24e)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ea3945a8a5)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x113e2043e)) (leaf 0x3b03e0700d91ac3204c058))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 1 7 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 14 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 28 4 (by decide))⟩,(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e639c728e3)) (.fork (leaf 0x1be17c2b81f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xbfd782ee)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12d82a)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0xf21d42a835) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xdcdb224a)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1c22844f891) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x10de14426)) (leaf 0x1ee3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1b43584d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xced96242)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xb615429813) (leaf 0x102dfe260)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x18622c41803) (leaf 0x14d693524))) (.fork (.fork (leaf 0xb613425843) (leaf 0xe75c738c)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee3cc6b8d3)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1378be)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 4 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe37c6789f)) (.fork (leaf 0xc217c2b84f) (leaf 0x125643484))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xbbd702de)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023fc60881)) (.fork (leaf 0x15e2444788b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xf25dd256)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd9dac248)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x20230440841)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x10ae0e41a)) (leaf 0x1ba35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ee39c718a7)) (.fork (leaf 0xf61bc3686b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xcad8e240)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1322240c809)) (.fork (leaf 0x10f195) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xffdf825e)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x104a07) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xb212422809) (leaf 0x128820)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1368bc)) (leaf 0x1be36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 3 3 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xe61ac33863) (leaf 0x12d653278))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xc357f2fc)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x6704e)) (.fork (leaf 0x1a224446889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12e8ac)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fe3bc678af)) (.fork (leaf 0xfe1dc2b837) (leaf 0x144e82502))) (.fork (.fork (leaf 0x109145) (leaf 0xdf5b736c)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da3345688d)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x110e1a268)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d239c728c9)) (.fork (leaf 0xe21bc3584f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd259d338)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xba16c0e81b)) (.fork (leaf 0x1722844c889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xea15429845) (leaf 0x105603262)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19226444809) (leaf 0x1478de))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xeadce252)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xb2d5e2ba)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11de34270)) (leaf 0x3b83f0700dd1b43304e05c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 31 3 (by decide))⟩,(low h 110 [109, 112, 102, 126, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ba1742a81d) (leaf 0x13a844))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb8d6a236)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023fc7b8df)) (.fork (leaf 0x19a2344580d) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf05d9256)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1021c436831) (leaf 0x13d673282))) (.fork (.fork (leaf 0x10210418821) (leaf 0xd7da8248)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2844f88f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x109e0c416)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xe21a433829) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x120810)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x12620c09803)) (.fork (leaf 0x1aa2644a893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc214426811) (leaf 0xfedf625e)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1f23d4798e5)) (.fork (leaf 0xf61cc3585b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe3dc024e)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x17e2ec578ab)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x114e22442)) (leaf 0x1ba36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 22 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021842c851) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x11e80c)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x5602c)) (.fork (leaf 0x19e2bc4780f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf85e925a)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x108175) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x12681c)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023c440871)) (leaf 0x340380600a113826048020)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1348b8)) (leaf 0x1ee35c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1da1b42682d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xd0d9a244)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xbe15c0f817)) (.fork (leaf 0x13225c4a889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x103e00260)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13224444809) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1298a2)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb0d5a2b2)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x11be3026e)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(low h 80 [78, 76, 72, 96, 112, 16] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2023846f8a1)) (.fork (leaf 0xbe16c2b81f) (leaf 0x13b846))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xbdd742e6)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023c460881)) (.fork (leaf 0x19e2bc4888f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xf45e1258)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1da394668ad)) (.fork (leaf 0x1e61cc31833) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdbdb024a)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0xee19c2b847)) (.fork (leaf 0x1822844f899) (leaf 0x2b5))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x10ce12422)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ee39c638a7)) (.fork (leaf 0xf61ac3182b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x121892)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xba1340e80d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1508f0))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1308b0)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x20220438861) (leaf 0x14c691520))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe65c5388)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de39c678c7)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x117e2826c)) (leaf 0x1b632c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xe61ac31823) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x11f80e)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x79072)) (.fork (leaf 0x12e25449883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc214427811) (leaf 0xfbdf025c)) (leaf 0x1be344678cb)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e634c59873)) (.fork (leaf 0x1021e43b859) (leaf 0x145e84506))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xe0dba24c)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x17e2dc4f897)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x111e1c436)) (leaf 0x1f23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e23a473869)) (.fork (leaf 0xde1ac3382f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd45a1246)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x7a0d416825)) (.fork (leaf 0x17627c4d88b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xb215422815) (leaf 0x106e06262)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023e47b8d9)) (.fork (leaf 0x15623c45883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xecdd2254)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xb4d62234)) (leaf 0x1da2f4568ab)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11fe38270)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 21 5 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 13 7 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 1 3 (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x21ec69b420f841e259c109442f8c5624c2216c801101a252a02dc05b0a5e24da1bdc79506f510ae49985ef0cc61a1a214c715033d10966b984bb1ae9107649986ad0cbe1a2a20ac6af0d1106c64c181b0864b0c9449b43df90220f7a209cb6316f1100e5d68239175d100640787e087ef24cc2f4868e87d721a44ef886c87d317bc1f2c5bd0b690f7e35d891287bb35740e98d5e878333141e08cc687b725b408143d9993232b21ebcd0103a2340a1eacd7707a907560ea8d8087ab07546bf43d390ea21cc4a543d191d61ad448943cf8dc624ea1e5c937090a0c9a1e3c6530b690e9e31d863f12950e963a989bd0ea10e8e49a873513c21cca0eacd7b03aa35f21d0c6650cc6067a0dac1b512610e763ac875b12950e5e49b874b13c21d221cac35907e50e4e37088d9107d0e0e357868886f71e4c0cf4379926e0ca44ce832486530ca449b43758cbe24fa1b1c1d5098d0cfe2e3893a85cb128449f42df85ca0b7c0cc431991be230a173c14104590b7649885d70c5509660f1825885b70efc1dd81a085b3179c15e42d7835e24c2169c93f11a6239c16942d58e9a277c3a842d3919224fa168c833106a067a167c8ef127d0b363f487e312950af62eb88350b690ae64988635139218ba15bc10d021e068215ac22d130a08a2158c36706c60662157c32f066a0682156cd9b1b55080e1018c0c8557080c60542a18406302214ec203180d0a6e1018c0481e703cc592429981e62c8a14bc0f316410a560798b1e852703cc58e41db83b62c5a148c1db16290a3e0ed8b12851b076c588428b83b62c3a0eec1dd15f10a260ee8af6850f077457a426f83ba2bca132c1dd15e1098610e8a9484bf0874549425b843a2a42127c21d151d092e0ae8a72840b08145314247840a2982103c20714a9087e1038a5283eb291410f81f5146d091610f8a328483248c157423f813a108c07f423d86e2066211dc93708fa0b2c1904221983e308410bc6f7059a24da101cc010002300a0ffc1ab126107e607f802d020907ce49a830b00ba0c4a0f0c35b07760aec1d941dd95da06ec57741db96162c340a6c5dd029a24c20bccafb13022bf20b7cb271652057e0b78179125e17b449840f39632072c58d40e781ce2b0a005c00b15a62b0c0af800b03f6087456980f3150a2a54553800b15aa2ac455d415f953225e454d40f3958629ec4b88a7c80170884079821d152e07ec544821714f20814534815f03ba07840f981f903b6002c6d48da713f1002e0058a0683b7076c50a41f983fe287a0f9c1f9145907860f98a3c83bb0774526415f8406296a079c21d03f60574102820715562ab454c8a9b152a2a145438a7b14ea298c52a80f303ea078451a8a37146228940af8a2281e7291451f80f284432ac455f421f843e28840d38a22843f0784512421d951606fc54641fb82ba085c53b415d843a087c0fd81f503c2291c5248a41146a28dc5188a2502ba288a10fc20714ad08761028a64842f085c103820314b1085e1028a66840f293c0018a50840b29740d48a5e840707740fd8a4a83bb07cc0ee8a3a83e707e40f98a2a83f307fc0fc8a1c83ff07fc1018da71b4a27da101c00b140907fe0ed8a1283f707740fa8a3883bb07cc0ee8a2883e707e40f98a1a83f307e40fd8da51b4627d20fdc00b140507e60ed8a1083eb07740f08a2683bb07cc0ee8a1883e707cc0fa8da31b4227ca0fac00b140107ce0ed8a0e83c3077450b81e103e6367c6ce89ee83e7002c4fe41e183b6282a0eec1dd03c236846cf89f083c3002c4ff41dd941a076e4938a088017248c4fd4009801226d400541d9801226cc00541d5801226c400541d3801226bc00541d1801226ac00540078012265c0054005800a256c00341cb800a256400341bf800a255c0034003800a255400340018002254c00141bb8002254400141a98002253c00141a78002253400141a5925224944a341a1924e248c4a2419f924a24a44a141999246249c4a041979222002a0cac90f0015064647d800a830f207400541858bbe001a0c1c5470005059629b800682c713fc001415f89fa000a0aec4fb0005056e00384f90009056600384f70009055e00384f50009055600384f10009054e00184ed0001054600184eb0001053e00184e90001051e00184e7000104fe00184e5000104be00184e3000104b600484e1001504ae00484dd001504a625f8008824f12440044125891a0022091c43300110486218800882370b6c002411785ae001207ec2d5000903c6169800481ab0b3c00240d385320002068c297000102c614a8000815f0a4c00040ad82be0012055c15b000902a60ac8004814f055c00240a582aa0012051c153000902860a880048123053c002408f825e000203ec12d000101ee095800080eb04a40004073824e0002038c0b1000901be057800480db02b4002406b81560012034c0a90009019e052800480cb0284002406380ea0012030c0730009017e038800480bb01bc002404980da0012022c06b000900de0348004805b0194002402b80c60012014c02d0001009e0158000804b00a40004023804a0002010c0230001007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d00560028017000d004e00080150005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2f8c101424f97c2093a123cbdf048d0a6e5ed8244800f14cc14d800717b210bc5f44007800e2fda299cbc30a632ec4297cb9b0a5b2e1c237cb7707bb2d84149cb4d051705bc59c426595ba027a0b7c2f902de0a4c1458aff15b609920b7c16f16550be656282ad953a2aca046ca3101190986517808c84bf0ab412f82611b21097e12f8d98855b0ab417c82611b1d0be612f8d9685570aac6ad846f1aa50aae1ee8d6285430a846ac846f1aa10a861ee8d60853b0a742138cfe853b0f5c6854297852e109c67e429787ae342214ac295052e08846154297800a30e214ac2ed188d0a3e1478295044230a214ac005186d0a3e1768c44851b0a341478221184d0a3e0028c34851b0bb4621426f84de0a341108c24851b0014619426f85da3102101c20304de10bc5f8426f800e2ffa127c2ab049e10bc5f7424f800e2ff2123c2a1048e10bc5f64247800e2fea122c29d048a10bc5f54245800e2fe210fc21f052e02f4581828e843f05bc597409f813e0a54146826f1601027e0b78b2c811b093c04f808d048e087c12282f88a5720b449d45259aaa08746ab4131837605d40a281308a3f000438c86f10d9909ee49986af04f501e60d480b5013201e21f2c1bb07c910fe0d4843e88e711cc49f4445828211121efc1a901020d7c03c400980120f7a1e8c00907a10966499825d04b1147649f88db105e230a15ec1bb05790b660dd82d88a330ec44cf83b2831b0ed44b783ae831724bc0c5897f03190f6e1ed8106874b0e9449b45178d1224ca059c1bf0165144e311892e8a230004366450f908224ea285c749126d141e34589328a0b1a1c499429f80020a7a281c73b1269140639c893485ab0b5449b44ff8ea624da21ac1bb026107460e8843486170c2c49a4309834e00ba0e5c309126905860e58160835b06b44984077831624ba001c00300ed13f60c6892e831f063c497446188c224f227dc1bb0b690c8e191893686270c4c49a4311862224d2186c30d126913e6421893a89ef211449d44f58c3e24ba279c619125d13c6310892e89df186c49744ed908e24ea275c735126907660ec890c86570cac49b4321864224da274c8c9127d139e004891289cb230449f44e38d1a24ca270c83d1275137e465893e850f231c49f425b918624fa103c6891265010e34289328083010c02089350a2624ba05ec287017a2b8456c8ad7022902f612d8ab1156a081c54c80bd153513764998687139e1a2a0c4c189125d136e17982fb0331136649f88f10cbe124a063c0c9018e06620ffc93102ea05140ff44d784fe014407f44d596ba19045af4393872624ea266c1a70e22149c28344c7927a269423042f985f2290a256c4ad1ae113162568d6e84b7096c566408d811a29ba04fc09f14fd130e49a803d00c60c32260c09d04fe088a25fcc75066e31da041c1a906ce020a259cbad0cee2eba257ccc50f6e331a243c935061603f4186442f97ce05e45f2434797722eec5d68baf174226545cc433f98ea1d7c63b430f861e24d2193c0d912ea035a142c6af0d0909ee2c1868484971a5c343421d890e22d449b41fb926a0c4c4af830e836706cc49841dd846208aa0edc50d0e6905e60bc82850d6624c20bcc27b126505ce49885db085d0576081820e82770c9c49b4109834e141a081c13b067e24ba079c7810efa067a073c10312de0422072c3bd07722522066cc75068e31da005c179095e03cc0ed8205161207741258173001605740fd821d15d22b5c5758a991562039454c8ad714d60332072ca73150e039c54c8ad714f60392073ca9515062a4c5548abb01ce2b3a0b9c17315462ac455c424b9562092c55d8ad100162baa257c16f166505e65a38b45095e2cd40bc8b36895f0814582829105320a260b78b30840b0a24257825b15a208141258abc895f2b9c12d8acb15862b9456c897d15ad096e1028ab11571081e0fa8a9e840b07d40b98aa483eb096c25784b3040a081c17c81f48967023453844af813e2a0217cca3f00b22902003cbf3000e2fd2002cc2d000a30ba176cc3b05f230ec1768c3c85f324d42578c3b05f230f2257c9370e2630f2213ccf7084e33d2237c46f1276353c4508d4c88df24d4237893b1a9a228c6a7446f925e35342378d4e895b24ec6b684831ad509866c581d91b19097e6c980091b29092e0b98aa904c2027c0fd8a8482e7097c0b9808d049505ce04f8a82811b29ac0468a6c82df2c9c0b98b2702de24cc2f98b2882e724bc59481731279027e53d809f14f906be6378c83190a31d463b8c69134e317a041c08300f106ae49881ab014206ba255c93f11b6194446444a5927e1dfc239435586aa12863af8934869b0d5c1a681a08937110c24bc0970341124e49f88c113ca232211ec36d04791246241893a891f24dc15781a1009a0de2246c3ab01e20ec2245c61d125d122649b842300a60c820afc15f0be624ca241c8dd094a24fa23cc1e503ce0662239c8d9104e232a134c69f04d224ba234c46308ce252222fc92f02d224bc09c81b9031d115611981390429114e15b81a10076038a0a4c149044510fe0f3807880b708cc0f281350429016602d8059126110f621f843d0331114623284691291113e3b787750349112e157830c888f20fc49d4445846608aa221c2230452028c220c235034110de34f84090867022c06c44319a6a) (ReplayFast.packedGroup 6 0x72c4d083108c1f0e1c4d483888ba3128c1c443838b060e0a2e7c9a50729155e2b385948a77173c2ab43d78b9e0f5a110c5d10a7502362e48220800b17442e4808d000a31aa146c5c905190a4e2e8808d05262f2a147c5c9051d15162e48544843f174410f42058ba2081205ec5d1017909be04685c90ba209bc65a40078ba2172404680068a5b02342e885c90a5910be2e8808d085d0a2e2e8808d0515091604685d10b92091464842df8ba2023416f4539811a17441498bc482ef1744046817682df1744046816e84cb17440468264813f1744046809e84971744046824b17450a6600582988a4b149429c42ab8a4a0aaa150c5250541109e29284268ab3183c2ac42978b9e0a5a14ec5cf19ce0a72322c60f1a25190e3078d1481c3043c01c80e084b324cc13c82588c7f066411e82c907550a1614289328c77100c5dc46398c3a07444a4463781be257406e45dd8de2177231ac7850f0e067a319c0bb020918c608b81a0891724bc28989c5091506b60d6898b036918be1ff862d806a0362315c9370a5222cc28543c5878a0f344a44629926a0cd401d83108c4f24fc32f88f309c917ee64e83c10bf5189625c814b04490fae2c7882707d5188e08185c504291076499865f1266107435689cd0d091886413858f09ed187e04685d102de104c0bb84d51695187619883331291186e38d8515900e1f8206dc0db12ce037a284c5150a12042230cc93d08d605a42304617810a08d410a4615807e1024219460d98c224dc6418c850b0312fc6348c4918a50e561fd83948523075426283d50c19002e2e882910c2a2d2430885810015185610f800a8c23070459a460f9a1a14ac68745d195f6040c57e45258a4a24f22e4c5c90ba224d2306cd8904bd160610280bc881b1604290843e858710142068948831b0b0c1dd818c8c132b6408a8ad68afb15f42c0819e808f014c0198308806300c402383088c0f228449d42c7858e0a7a281c6f1033d14062808502867b0cf40d04605810201e20e7cb5d039e2d7a300c4d50bff2d2c17645fb994a17ce65c8ccc813f2ac404f426180820362046c261008202322f6cc5318d117965ae864916bd178e06e804501b107065ae81c116bd178604e80fe8bbf2e145c645dd8da614422e9c0930165174660783cf1821173e674840f19d514064db85008b9b13ec0cf45cb997a33422e4cc0f055230422e3c05502cd170e0b081a08b772e345d045b98a1a067a0b2c4eb02ca140a065c0cb04f203fa2dbc76b0ed2252a2dac0bf018206622d9c21d090a142a2d8c6d90a3d16be49a846b007e0c2a2d6c227130608a22d5c19f0b4204222d4c6650b3a10fc1d045a78086273428345a586e211e40cc80750419168e11981410af116862fb85f5033d167e0b581988b3b17c42f7819e887f1434084437186e202fc21f459b846a025c11345998bde0f922cbc8291056067a2cac6d50a2115d641485748b2709ac4a440498092017c06f41c9896a12ec27241c38386072416d4591833211e4098458f90ee21e40d2458d91b6096a2c4c17904ee141a01ec92f037a00f40c54579845625cc11641b1926206c416b44838946120c12d457785d603042b445758dae147a219c267086515ce1398281129115c635386950a2d15be152829e82cf00cc0608167061115b635386930a0d15ae0dc81bd05b510fe04d807f087d120e241893a8ad300d40bd830885fb0bf417f81988acf20bc418819e8acb20bc2b1c6ef0a21102e20587ef1269158666883c08abf24cc2f4869709c514de49985f70b0e010a29ac0e112d2036a299cca1197514c66508cb48a5f31ec648452d800a319225ecc4f18c90a6e6278c6a84430a6c11044ad97662f12237cbb3179510be1258b9c87d32e245ce43dd97122e8a0bbc17716f10f1e59d8b5485db2cec5a7426f84de14dc651426f848a14d46494245800e10bc63e4007800a0bb46334005800a09141378007182d00160028c50848b0b7c122853317b90b7e1498531178d0a4e145852f17690a2e125852d173d092e125846f1715092e0bb83dd16f505de0b7829316c905be0b7828b16a105be132816f167900be0bb893302d205f4125892e801b003c00681a700a60b7c01742f9926617dc357857f0d090ace2fa882b0376175c2df83c6855b06ec418866307d107d625e82b2813f07d4563809f05f22b7a132c1f504ca0ab456442ab855612b229cc539095915766998d3e8ab734c469f45599a2e34922abcce5053915566618cd68aa7330466b4551998633522a7ccc119a9153664c8cae8a9731c4643454998e6321a2a3cc731911151614a8c5a84072f44101454397a6080a2a0cbab177914fe5d48bbc8a7b2eac5df429997022e52005c00b16e10a460058b6e83eb0a440fa8aa085232a7455b425f9b06097a144cd831b0d02f605e8b58843f02f45ab400b817a002c5ad4205843e2cfa05ec53d05120a6414880bd040a2c1a29ec21f168514ee10f8b4084bf361412f41d59af20752256cd69095913166b384c48557352c15545399a920aaa150cd470541109e6a282a0853b33cc14e429799e20a5a1ebccef07ae109c67d43d787ae341a29bcc8f0a6b31e4217cc6305db00146264295983a0a52147cc1b051d0a3660c828c844330541374005800e0bb40028c130442308a002c00518610bb61768c3e8407))) (q (q (ReplayFast.packedGroup 6 0x31820e2cba7068d070e0e181c501c90926126824903411d5e5b981eb16e91d4e5cc8ba50c75099639b82648e8b0ffc3a247198d7e34b2364c7190e36067a2cfc4090d9105c60b8859e8ea312b4046474f8882068404482148e9b24ec43b86928e970ecc4b983b48e932e142018b8d0d9d1d1e4d283f28e8b10843a1c0bb07e505be39b8ac30c1205ba3a0c19f0d96144239fc937090a0bd4190473b888208b239cc2650e6f2a640628a9a8c9b2e3c5d0864c8e6b0f5c636440d87be0f6a172c4b506ba128c4d682e487fb1c5c20643f587ea0ff2390c10f0e41194625c86508e670b2c25c86528e6324cc32b84dc869b31d41a68c768e5f02741d6472d848e2edc5e4435b86b606621d6c3ab13520eb2394c72909c91cae16d818d076202540d042478b92091a046c5c90119093e2e4824e8a8717242a142038b92080a003c5c9000d14b62e4852c848b1724122472993a6137a393c1a105b60a9c1c747258922137a1d7c4b9012e0eba391c35b05760a7a064c0c900a20c22390c0390a69113649985f504f5052e0a5844c835f31bc0d74319927e1dfc18c471f927e1e2c27244af895e32c22efcbb9068e12cc2ef471d8922236c106464b96ba192c5af466d98ea1db463b464d88062eda270c46d09c1181e38d85270a1511b6236860712690cf6326866c819b31d463b80cd067913c64db84f08e27040c41383928d2b1a5434e894a8e17021407145d3810a174a2f3c13f029e179c2de85d50b991c2641883e4846f08dc1188948889f08cc0a18226827724dc19589630275104663a844f18ed101e20884068e0f0dcc27247058af208cc24d4703813a107c1d545c997ae09b45ea40bd8b9202f43808b52817b02f45b5470196ba2d7c5a5899116911bfe6468373191517362b385cc8dfb27a422346fb892223641c644958922125427446f98116099c10686f79326082a023c171008d1b4e204803f064d01ae49d850f13b613da034c57b0afe067a032c06900d6019405941f9883e07e2079c6d301e614421fec3fd1291084e109896b042907363bf86f6838b07140e682da87230e3c4b583908def2364310454189a624f229ec5410a7a2eb45d78ba5132a2e62379c93b11b6111a322c7e70efe1f82321c011002608f4162841b0755188649f825b13ae137a2accc7518ee12fc3b98934853b03944a484a707150a3614e8558848f091c146421f843e2daa2e4c0bd16d90de63218d22852b0de46648cde851f0a3c2e4829518b917ae1478c5887af0a3c62b437987ae191214bcce3052d08761bc821c8aaf05442ab407b8c4224ea039c07b00e510362f5840c808f02dc02345dd8e1a17722d8c41b05c20fca2b8c8290b6115b62b689328acb1e3c2b245698ae224ca21cc93f11b2209c46142e985de15a2163c2f3058d0b261748439059108ae3c9822a899b143426641ad835a24c22d3c5a7126515d63be8574878f08841e346ef86b60eda376c8ef09bd1bae46f82868dd323cc143443b88760662373c65704b51b963708934858f10e416346e399c20a5a29dc61d06250ad613c82b4820f04144b08106848314ec2ac407186821b744a4406782de05dc20981c1169101960328067042101b6154824080d701ac038821080d301a403682108cbb197432d819e8ba7007400d80150882174a36fc8e103b109a64998269040e275428246dd98ea0d1463b43518dae14421a0cc7718ea0d041a886db926e0cfc49a435598ea269c63b434586aa0d1449b46d9926617a435584e28da324cc103850502f2275411444298e2e10a2367cba1176d09965588264835f06bc30645d3856e174a220c23308811b3649d85c1088d1b2e3c4878d033d1b2601a830a8d8f24cc0cf83a10b0a010a11dc93705c608ea362c9370276266c19246c391de11ca266c5eb0999052625c8148832704dc0c9445784da09741c1c38312650c3e49a830f13320c3216bc45b08ae0b5a360c05d00c2035a05ac0b5016e0662203c4071291130e24384c303411afe3218d208d7b02741e7416b925e05ac0c446998d32226c0ec46bb93320e3235cc5870b0a067a35bc0ff12ea040234dc9330b0e1a6a359c10309c10f3e1d8899b075d0aa615483cf12691aa61c8896907151a6e0a3812f0d3624ca349c69312751a9e10b82cb10de272443446a3813a0ec2350c04d07b51a7e49d88d9104e1a4a0c4c92f08d6062233ac675126508761928329043a085c432469b8d2e167428246938a1e271427646918cbe23c44664189807e0622225c93505c6112a347c1350466083a346c04d020d1a2e2f4892e8d1300ec06d468780960682342c6f30a211a0646d88cc823b047413180d6845720bc33e4227845625b4113467f826e099c106467d8e2a165206fc03b0812037a33dc9330cae1a5c26e467984da083233bc1790d5619da2c5c69f01ae00ea024c58b009119b633689328cef0274111407380e604c233ac6ab0a6d19ce41388ef119919b6355855e8cd7040c27e40778d2e1a6c03b46698b0e0dea32ac65503f212340d0466798be24dc63f8c81067e312c25e465991e2139232ac10d012a04120ebcb5d16be075c0ef81a08ca7108c328c09d0755192610680a704210f7e088811312910b261ad82c90add026e04d83de84cb099430446478afe17c4291843e8a0724dc49888b305ba140c1cb41cb926a) (ReplayFast.packedGroup 6 0x59c0fa42198836013c02a823d03321ee43ba87b7015e260c10c819b012e170a17cc4cf127e0be42f885ef0c6a10e449d414b8596052a31dc37108e2066217cc4cf0f9e2e646b2893f055224ec34f88d90d8610e441384e919621dfc3c2837310a21c2431a854112761a7c428870900d2214c6948cd911d621d4218882711b234645e087ad0ad21ecc17c869d0c062e145a58b5f08060a6439c821f0a7e08845c88b53174a1f1c31d87490f360b8414785eb0e8a165e49a8c490a5e15546298c610a9206bc6348d430b2d1f3e49f84d9106a20cc2a08069083915ee2bd841c84bf24fc46c825e8f9724ec44f85bd10620e4a374c93f0cbe1ba20e3c1c703411d7e068843a8a1314240d2427384e61d7a0ecc7f303b11c5e08c811f823e068237ec47508c11bde29785dd074119e637b86788d8724fc3bd86c283b3235c0ec41db926a1c5c0ed44e18dfa13823e4c1a1055e013c196447582f611d2280c50112691f1e30086110f2d1f1602b827f0c151f0e6a18426810b02142ec4065810a01923e0c0af06551efe21f80590d891ef613680d88d9f2e3436782e08c030f1c3cb86010a751ede00f87b681fb035407e832c8f77035407e813a8c17108c3b746038c16180c22347b9888a126c3dbc11707611ed60278577866a1b1204cc17b02ea0664063809888eb05d40cc447180aa15da0fac47103ea11d23d9c6570d2e1eb22eec8330bb91ec614389ed04b5195605d827f013a107c32a47ad8a0a270c27147ab927e209c26c424f976e093a333c3d70ccd0e5e02c839682df2ac40b747a999060fd2259c75109660d223d2c33f18951b9637284ea8f3b1b8439e4189925e099c0c447798fba010a178c2f1053d1dae49b8c5f067e1daa3a3c0cd037e10422cbc3f50b2d1c8e49b8c61097e1e7a388c41f0b9d19f620f80bb0e8d165e3c8824084bf159c31041d583aa097a123c46f0f4a091a200c58308010a5e666829689db225c43984ec83df17ac636407983de01e20b9c173126113062cb867d033d07b625a81ed098105ce2d0819f0a4e1aac0b94245926a0bac1224691813e0bb2333cc6d0cc3320c2d7465b8946022c10846478cce34ea319c8270d21179e02680028483181c12043dd970a2e341ee879c841324bc13382090311151665f8cd0820f107c04e810689af031c26b434f85361e443ae833f18c212f21a4cb850516100c3a84153846e0d3c1a440f38e2a054c079454382a619842f3428f8a860a3a101c203051d14e62a185448513080c2a241d583aa0a221fac3f50a71181e1fa8caa8b5f0fd4654421f843e16ba05ec0bd0b5d093e5e7824e8a772da429d45d984da03722b1c7790ac5167e2cf8934886b10d449f42e585ca24fa2abc607126d07360e6893e816f051c2ab400d816e00322ccc2a30e450cf619e89328a5f1c44323407380fa01ca217c65b105617642cc408d885e0232065c0ff019614ba28ac7e70a290f7e1ef86328d43043c350407f80fe01e204cc09901fd1096212808c8f4f022405944e791ea139a390c17904f2010a326cbb708dd0fe61fc864c86930d24220429382060832123c293048d12b620983dc885f10bc20184ac8be717cc14b44fd8e420b6a0c7c18f12ba13f23aecc810eb90fe63d28bb687e70d641fc83f28f4b12cc5cc47a18f4202323a1c41f0e851a8e20f86a28f47027413f86b686f30de469647a18ee212b2336cc4b126a24dc63084bf0ed5131663a8c770cda1312315c6f10c55199e69682970d7d0d563ae83550ccd1e7e63487908f3b100c5db43b586b203941da41dd84e607723cdcbcd049d1e5e5b3853a8f2331fc3ae478d84fe08fa1a4c349046d096649980b904b11e0e4c982248f030794260c14509811df62098b8e8eeb16b424684408ee3104c1f4456186b2156616d83b08aab31d463b85590ee2252a24bcc5518d10eae63f875d1949086610c821b07550ec61da83b1057e125a170cbc9048d090665e85550ac20904371855b0d7e34b469d842705210a7e162829e855724d417082aa85bf0b7c046467782f21aac33b8993013a0892174c095020d014602880b705d11dce034819f006b148c084400d806a00323b7c09d0d6d14be0bc804288a71924229452d8a5a001c297876d897e31223b5c4bd0a5d139e35884e68ed3168c24d476791ce137a3b2c66109f7175427d4737846a1cda3b1c48d08851d8629381088ac71b5c2b142a185420a423afc231045904ce09e81328eaf12ec25a847284932eb41248bae8e6f024c11646ff837e069230fc5d907c91726296852e898b1d940d243d5898a0f52033c7570e6e019a2a6c7570e6e187a297c6ff0a5d00163ab87370b920012149c7370eae0a4a29cc6ff0a990f6637f83d884df1bfc39b87570b9209ba296c7370eae14b2217c7370eae10ba145c7370eae0a2a16fc7370eae0b7a212c7370eae14e20bbc7370eae05da04fc737013d104e3ab841284971d5c39b824a85331d5c14c400b8eae002c5c08b9683ab10940ea43d5884a0f523aec6ff192916be3ab8b7e8a771d5c5be43f58dfe325a155c3f50a75091649a83ff0b5d001e3ab86ff0e6e001c297824d04890a4621282ab05211d6e248808b0c1d1c76045871c88df11bc12346e7927e236c37346eb86c21dfc1c74435850e27ac3834133826610d21a3c93f0efe1baa126cc5f06aa)) (q (ReplayFast.packedGroup 6 0x1fa436f40cf8e7208845a9879705da104c1ee8b850516100c237405585ea015204cc935113e1b92047c59d0f6501d649f88d900e901f61d081c880eb159c12d405580aa1f12036c5670742096a02ac08f0a5624ec267893f11b20154036848507fe02640cd84a50efe067425d825b03d6198c33280cf057e0b1431d807d00ea07740a5893f0efe160c49d889f0fce099421485f103e9052e0ba862908821c1410782810992116415584a6819f133c49f808f0a5624ec46c819b0efe096c332866300aa0ffc04c841b00da033c31481a30882052c04e41a380da121419781ca8337015405d841b07e5033e49d84cf127e236412d81eb0836015424286e1113e1bdc1c9869f0f6a1cfc0ff810310f611040a580970f92168c0a0819a813307340d1408f92760154267823d127e01b4242841b07fe11c41208371013218a4067863b0b22051409a808f03761dfc21c87570cca166c0d082af0395023e02a83ff00da133c49f8471127609041b880990c52033c2c8863b026a05140ba86c3083608f404787570b3607740d082bf0992132c1da41cb83fe072c2ba86c90082167410c40cf86da0bc204cc93b104e227c12f839306da0262047c4cf1276015412086c306e211c41ff841b047a24fc0368373053e16c426484cb0c7616440dd8145026a18d412f8629051205d4258897304e618740478399019e072a144c7750b3607741d881a107360f2404740cf819e18e212fc93b113e0be2047c61d090a1d2c195852f02ea023c1e283c30f9109061ff893f0346160c2a0841c834724fc26981a3083a0dcc120423d80da11c40f28479047a0bc2120c0c50b6107fe19781fe83b30f642a7417588c60ccc0fd40558f8a24ec2678935113e1b840ba80550fce076c1324055899e24fc0ba893b11b20154295825b126a137c31084bb0dee1e040ec8056826305040d0405582ea24ec2678935113e1b8402a87e703b6099202ac175126a133c49f893b11b2227c370806d06e210e441381eb0dee111c081813103b2015411e82f883b3106c2428321058a16d41ca41a3927e10742bd857f04bd05d649a893b113e133c49f81d90f9623646b286e118923464036877f0ef61e1c3c283730c6a134c66c8cb100d216740d3852f178215a426484cb083a1ecc6308b99170a100c39c83710532088429f80bd05122e445d28bb90f360f5c636854705f214ac22386930d9a350c0d1874905c2314c3068c6907ea0b1c694843110ea21ec12085970f2223ac35a87470926081c0a081eb02e90b1e163843a85f324ec14f87130b210b36023819884cb24fc49d86e1094a10e434f8827109e03cc1d041d98d3a076210cc5750ee507d60fa850d066e1e720ffc2bf065507d629787be836f05e435b41af84fe07fa0d1c2210c021f1c59a8b530bfa184c20a8b4a82cf09b433c40c78d2a144a04cc1030b21023e30e8469062501b617a848502ce108c02b80fd00da0344267893b0f56108c02b8485013a09fc3c681010132031c03e808f045a06dc02f8440833b24fc32b831882cf01b429582a9099e24fc49d88d90d26106c0b380d1090a134c43a887b10e606743bf84a5024a1ec43ab88eb109e07ac3318665034618ec03e80750b3606bc2c1877f0a3e1b242ce84010ad20b320d7c7b5035e0abc3478384835f166c19586c501aa0684220819b0e09068e49a87e7113e076c260419d82ce01b40ce893b0eae106c3c080d10b6a0e520ceccd9099e24ec03686c3196214ac154893f11b21a4c43d887508620dc426983730992132c39c874500da133c49f8d430f0e1e142ce816701a214ac6b282a9126a1f2c31a8069034e1d7c23c81991a5201f40ce419b833605820cec569126a14bc5cc84030f662e1414c853f17823124144893b113e236468c8221017a2e445d28bb90f360f5c0ba820703b21ad4357859716960b845a987c70e9105d62018b99170a088405e8b91174a2ee43cd83d7053214fc1448c6118da151c49d889f088e040c68c826d0c06184c30b8b5f166a18043a482e118a6183463483f504820d3c3c8875106821b7406683e9046e168c0b08413033a17fa0b3c4cf00da14ac26c414b8f5610e43ab81eb0b59049649f865711be1ec2032c44100ca0682036c7c512760aa4267893f0d3e21ec41386c311b201b417c81eb0f9e106c242837108e2052c3ab8125009e059c081844708da11840ba81a3047a1ee20b3c13104310496267893f1276052c3ab806d08e20be41b888270d8623640f587cf083612140928461099205d423a823d015e0cb419a833306621ee40b3414b899e24fc17c865709a62f040368371090a24ec154869f10f6052c69486c3196210c441388d91a3212fc3e78b99170a0a64201853f0cc6106c6b2877f06e618d466c8265035e0c14181852f0f821bf20d7c2211896350c30c80bd05122cd45c886010ea61d243cd82e107ae314c2a481af07ea07d41208723063e1d2c1c041f588e20dc420d8485024a118423a82a4829712e40a541678ae602742588642824b0aa4242846d0602111c1968103015e1642036c935099e24fc17c866303d61f3c154893b0d3e1b0c413889f10f60e4c081813100da133c49f8635034e0dcc20d8371033202bc3a5838080db1bdc3ab8131083612141b88219064202bc23a84610992106c07e86c506420494057819900da) (ReplayFast.packedGroup 6 0xb6c14c414982920c02098c1c302610ed604383b4876f0aa449d858f104e143a047c08f1265062e497846b0372062a1b2c2a706210cde4e684f286331dfc21c4301897218fa160c6af02f208fa09dc01d003e24dc17182af058211f409d426187f6098204cc50d01310b8649f88270dcd0b5e1b284e0857304bc214843e836b24c428d863d057106ce49881b312ca06d20e5c5e50dfe071a0c4c92f02d206220d2c2790edd06062b386e682c71b2c1a940e786ba096a025c04b01cd03fe44f82e081b30c641c64083813a1cea03ac93f0efe01d2016c78b100e1c6c0e5802d0fc1017e1f581a4805b00b4413893a805b24f426980d9116624c40e58181126a1c6c0b1893d05d604fc097840b028e24cc041877300820edc02f813f025e1c6c0b18933028e1dcc1f881cb02c601041db840b01b600b4180405f87e2036c180806100be09fc16b830c81070364459878b11de24c40e58181126a1c6c0b1893d0816069c07f8059009625840848041076e027405d80db066e133c041808b05f60fb420c40ff81b222cc07f43018f1623bc49d893d0816133c04584e505f60fb437d81eb04fe168c16d40d981b20164293852301fd03660e58181126a1c6c0b1893d05d6102c37a880711de1e2c0848301008224ec2318467099e022c17d84cb07e20fb406c86fb04c603920b1c93d02c6134c4994163927624f426788ef094a058a041c0bb054e0a9423c80830e76066409e82b6876f102c134832701150cde49d84cf0d850c8e1ac83b681ff24c413f809d083e0fc407f42238f06088a180c9350a161d54084833707b90b86180893a8397161c49984d3127906060c0893309a624f20c0c93b0e36161c20e81630a3e060438d8587083a1e2c30d882711de0c8c045893d0816069c13381cb03d6150409b82b10866099c04583f905c110ce278852107e2178a0e5c4cf09c90606497852f099a24c413f80bb013a107c07f41638f16161c30d840b0e361bd440388ef034e051c09785a10b3a058c498892f127a05a42d983f1030224ec2958323011610cc1338039039614ac191826703d6148426f849d07f1072e24184e5039610f424f864900dd0606263893b104e0c8c2198267030215040f584cf09c91506045820d0e3a128c26f452184ce124421d82b107e5147e38d858700b210fc497878b0c36102c084804107e210ca21fc5f1087d145604b87a684b324cc4c6825889df24bc2ce84ee85bb24c429488b305b9094e13682530a2d0f4645783d08557203c155444d889a0dea1e8c81707a10dfe1bd893e81e7085c41980f280cf1534033892e8527067c29085aa843f087c5ae80bd040a2cdc59a898f16bd092e1bf8292826304c44984247848e033a0bbc1770495032623a80c8870b0e1449d423d91de08f20e7c829039d0d4e414835286731a5c19c41ff83fe24da289c7b3126505d6171817489ef1ed449b44ed89da24ea273c8b109cd0f0e49f84e913ce096a1b5c3c312650bee465893e80f30dac03c42bd8bea0af2059c08701650bde17b85c683cf1e142ee407f83ce01fa023c2fb008d03ce0a380f28113022414c44f18dda24fa26dc4cf1279124e00f801b038d123e23c873a88e30a9c1dd839088df010406c445985fa24da223c27f03f110ee24888db011619fa03ec37b00f9109e1dd839101aa0eca212c2db0e9510763bb8514806f0cac01b832083f302740fc441989220e2220ac8270dd9086610c893e88271ec449f429385520df4149844687f3128c0f483f381160e241c68649022e0192150cd391aca0a821f5c5c100f50fa632b88db09d10f76020830c87930a941c4408182061be2037c3fb01020f2431b838d00de18c21e4c3fb01020e22098c1b10366013c09843c585520e3a1e1c20713a2010a1dbc089076b0efc1c643b183d6195c22a439b8b6a18bc0cc4395927e1e2c37489eb0c4d0e4e2b3893e830b23640c2438b86e61dfc1c84079810201e21c2c5c511b613da16cc5bd05b10e0624884a309d10d96451893a82db05b42fc8932814b029410580ab014606b21a9c6d50d09044e089841902090d3e413893a869711040d0820f0122089a1a4c117076d0af633182bc868324cc32b855e867309b4045820c866302742d640df856e037a191c6570d01029604880a503590c7e227848e8633178c16d4153846608d40a9834b06a60682182c339046d0c062e286f285fb0b440cf837b0a3d0b3626d82cc85f3236c3c5867285e3010419342e99266168413d41cd926205a424281cc85c3099c01c8326851305e414442c784ce11040328139041d052e44e814a85571c3c32241af9262121402b81ae8233021c202811901ad0a7e32784fa85331aec1c54291971a1d4c5d385de851305342ed822284a309b40f582510a0902ce1df8095021a02ca125c73904422d4c3cb8b8f04960fe40674281884e0a420c2c93f0efe096a0aac93b02aa21e41f581850a1d091e145824684e704341744265973210920c7c18f125d03260cc82fd0191097e624876a83af24dc19189a30651031e49783a70bd2031c34a84f0818f24bc2f483a7018d073e3788594838f2d745af81d7125e135449881cf038d090649f865f0cb108f625d809d0919086632f84e483eb24fc477871e839b06f402781b083970d9438341a38116099c369419b95622b0c30483488297)))) (q (q (q (ReplayFast.packedGroup 6 0xa342ad8123099e24f2091cd650936048c629843d1a860a022acc4cf0631135e6248935126e317c19f866687bb133c24d43cf927a133c49f407980a201e20e5c1cb0ea10736629843c83670d6420d81cd03661562140c2810bf6191a1dac09d083e135a11cc3ff0e8507be62f893703de12b204bc097077e0f3a0dec3fb06b20f740de81b906020ed411c436f86de0dcc09240e786d2039a1aacc5518d20d5228bc7a50b910d361ac841f0e5508e630381a082b72ebc11c8bac819b007c00e80cc82b305640ad834c898b005400b80cc878b0fec04583c501fd12b633087a5067905362ce85cd029a088a24dc93f11e20b921f4c42f07d112263f685da88bb09dc497445b897a3292222c657127d104613f85e082472e6409143e986f6236c31942f98cae0be21afc7910bd505fe0f7817e867b314c19e41238efa048a1a9c77d09590cf62fc861686531e1c09242e5927e209c1f442c183d20b920b6c4bb088a126a022c70d02d900ae015804507b5086e5cc84030f4105fe33085810b5d057e20186ce804b13543be84d51782009419e8b9902472e84013c4030e5900965c2860c804705fc0af8023004e05ec498838309c605e40128029883e1dba013c17b126205fc499893f02be008c01380250052069c0f583a10cae1e4c49d835f02460b042b8821a8583057c0bd8931004605fc499835f004a009c19482c10fbe145a194c15f02f624c449f802302fe24cc0d383a10cae24ec1af8029004a009c0f58123105e1e4c1948029042e117424443298a220aa410dc45b05dd048e417879307061c541158217039e0d4c11f809d0846122413a828307b60ca423b83ad024612ec10d84b10b2613e21afc17f126624fc0d3893b126e0e840e7817f126624fc0d3893b126e0e843c980290ae2116c2cf4023804e008c04583fb0f7908a604585d083db05e435582288303060449f419b98a61792046c60915622b0c5e0892f09aa2cd40cd808d067a2e6203cc07903da066208ac115000d0a6e62a829a86b70d7c1ad436586ca24d20bec58d127d05b636a856482bf057c0be892f02da24c201ec92f02d211ac01e434d8822131449a84bf126d0336066834d0db5188616b854d166d186e16584b908461cba30cc4d50d221dc22fecb490bf9072e0e587708c2f19842d7824d18d1108621086a08c2705e413c82068097043c025453b904e24ea16bc2d70f2e14ec38082ec89b7209c26d893e84c3022c1304131826224c2306c4ad08061cb2303c41b00320afc2124131877e0eec0984603900618063f287e0821709fc04e80bb02150f760de81b907b9026604c89348bff0bb43b8409f813e1e5c29d87010d2117f62e18b530a76153459b869084070f1c219853d0ea6080a2d7cc850b5d17ae642860687eb32141fa45218bd614822fcc5eb18dd0f5e1eb85208bcb0f5c637421f843e2e422cbc21f1725002e10f800a817b02f45c84433817a2e4a1e3c0bd0015019e0338b8e85af1ce41e342218e72088204fc09f078d0a4e3c9843282af0b5c49d415582ae0552123c59700d501a6034829282ef05dc12342dd85ba24ca2abc78b0aad0ad604e82b48bbf134c49943618f160d8220ac415127d13ce279893e830b061449f45dd899e24f21f4c3e9127d106646c84188bb7238c34c40ff81fe24ea15cc13f05710c6618c893e866312ec19845d78e5224fa0bac1751269171e38a878906a5080e3cd82028a7f2e64201853e8b87027c11044959732100c24a45c1856e038a19bc337125d12ce41383ea851724c42fa828a85bb17d4142428b92621abc16e42658516099212fc25f1269103e20780dc855b175c1564265896609922bfc13903420adc2bf406f80de0fec2f144ff899e24f2056c0ad041d05ce49888b302e50206040892e885b24dc1ce842d09fd09de0bc82770b4d16f61ac84708b6b0aa437082448557160c15545b38836173a1aac72306aa1e4228ac235077e14522d8c4cf127d073e3878793039d12f63c8875d049a12f227ac1eb02f219c424d4337866e13d22cbc93b0b7a1a4c36a819e89db24ec46c84ec8b2b022c204825d0c590d1e1338454833b24fc0ce89ed068d13be4978147025e227c28684ee822b2b6408a8ad68a57031412b8042820b107c082450f8a56143a2c8cc61126e14842a5876d07ad0cee087804d02150c162bc844106760c122c7c10f0aff00e4071457b89a224ca2b0c4d312650436086870a8abf24d401f846b07fe0bac243436186c20eec3a5455786c20ecc1df42f3926e0b1417983208a9b24c45a484d50a350e8e44f83a281130b6c04481a0836706cc49844998a5612ec24c82fa8a9324dc37a88b30aad151e3c583730e6514862a38549049a31b2176c73905d9118649e846b08c1147e31589368a372d4c3cb450b81ca1aa227cc08b0422196c39244f3904e07d2177c93505de167a270c8db104e0faa263c4090871127e2698042893b190449743df84ea0f7a129c0c504ce1a2c12943f792661abc1fb4495974a2ee221ec93718be0cfc3cf43f987f224ea21cc8d90eb510d61b9835d0869072e32581ca884b0d64212443387fa0e8416c837a883b197c27444198922022c1c443f982061acc4f584f887d712ec25a84e8836705040dc81b282c7067c214816286cb0cbc1b242e784660b9a1eec41b0ac10c0625d84948533) (ReplayFast.packedGroup 6 0x882018c2ff02f600c206fc359031a02ec06f834c81c3099c070808a81bb02ec1fd80dc815b0bac15040a9815202b2210c08b04d612a4108402f87ea00bc499440d899e24f21f8c10b049a1982140cb49050224c21bcc587099901b61ac806c8543156c0bf871906f20752036c93d024601b449a84090cf901b649d84ff07ea24cc017893107e201b44978615126901b649986570542236c33d869b0b0a1f7403643f7892e077e0e2876d0755039e06180e68007077c00143f589a624f218ec13d044d0c6e23b8481063a0c6c2064113813a044a185c46d06150a064978b350c3102e605c827905010fa6087803b066a179a124c431079d082632982c5059907fe27e874a8397022c28584a70411056604e8937084607fa066c0cd02b209240e54331846e0cc204ac0950aad0a56694829486f30f3c0b4400991d6002214ac37912763464218829483ff0fa40ff844287d324dc026857687cb1c641e7400b843e002a013c353004d092606684c504910f0e1e384ac876b32c41e083b5097e0f0a173c14105ce088c0f584b287bb202427343d9926e201c2a443b598be24dc1da83c307ab1e942f6435598be24dc24b83d480e31b741ac835500e1071614d845a831f0714257818e80f3317c03c432b926e11ec199832a87ab0d7c3d283ae86530e143d2839c85930eac3d2845a84cb0f040e2422186a60b220bbc65d065100160bb826518aa00120dec221037a0a8a1e7cd3b0f850f1e62a85f882ff350c0bf418f87ea063a1e2c3d9031d0f0e3d4854e876b0fd42a741c587ea1542033c06703890ebe25e85ea873b12f465343858f22329a169c26d04ba141215cc52d05710536169893e80ef01dc499400f801e0532194c329033d0dbe49f88cf11d2137a0a1c1430ced0d8649f878f105e0bea14cc35905310d5e352894a852f0f0414b435581ca12c4351433f99620f042e543298baa0f92143c93f050e1392120c241127d053e0a7812f00f90c4649f88ef104e23643bd82fa850f27ac1434037859600da175ccb1078217ca174c3c10a890b9600a801d0b36260c3b4426f84de0f040dc42e1857e0d82160cb9908060b04326424384860392169c8d10ecd0b065a482c112610b26201824e858324bc59a84d50bfd01e603c8ca48483209c12042b998be24dc28b8006836710c40d942a384421882150c93f0f26147214acd3b1a3a34ac0d982a0810f021c1df838e84e7107c139407986aa01e2140c423013a0cea11cc7af0e81082607282c3071d06f60de82d683df0a8c0d041cd808213aa0e0c0bb084106f6308851a805f00bc49d419d9a3a06720dccccd052906ce35f855c833b1afc697418f997a154a0c5c3c70a79002e005853c82ff359429241699aca0f520a6c011076904c600f860682470b0449f41118b0e0ae2085c17f03dd019e16b8066820b0d5c25040e784ba0982053c41f021500be017893c811f1ffc300408987b2154203cc93518920732017c02f099e24fc32b88db09b60f0a03bc5830d5a169a035c2a90b6e0c4201ec4090e4d00be01784d3127900be0358935081224f401782c9013a09fc01e83cf1276209c46d865701ce19f434d83e900f20532035c93b007a227c1e7802f0bba209c1728853070900f61fd8359127a24bc0b483cf1276236c017847f099e2694172885300ee0f3c32b803d127a24ec01784cf00d60d64399406b926e02242c1856d00d502261fd83590cf901de49a824508d600fc23082a90892143c33581b90ad60ebc261403d86b224f44978169127600bc25c803d04fe027426580bb083e06e408981050a320f7408883bd0c4a1144053818e807b0d6432a402f879e24ec413865711b6039c01e802f0812048c28985f10bde24f426782e106f619f201ec077079e195c49d88db104e023c073802f125e24f42af892f007e05a4104803d011101de0178409127a0f3c49d88db0cae209c073867d00ee048c1e786570b0615b449b812312760f3c140806a80ef24ec1e788db0cae12cc0478827005e24bc01f893d08d605a409181c1037a01dc2c487310365023e017893d079e062c175836f047100be0ce83cf1276209c46d8123126a00bc49b852f0cae24f4267851301ce0b842f7837b07f619f2017c08f02460f3c0ce8697126a195c49e81c107ee24ec1e7882711b624f4242865704ee00bc07384cb099204c41e241c18b060702047c19d126a048c1e7893d00aa023a0f3c00b0a7d023e49b81e7011e133c194419d833a24f41ac83fb0cf9070606285b2833b24d409183cf0cae160c2b6893b03820b4c49d819d125d0b4e140806b8e1e203c1e88489104e236c32b82e105ca0b4c1ce82d50a460dec2df806b10e6212c427842c8503133c49e41c1925e24ec49b819d927a0f3c46d8657024612cc0b4819d05c21e543c982e9036609fa0cec4cf1279062e32b84cf0339048e49e81230176107c2e741238246027413f83cf1276062c0a6c6570d360fa427085c505c21e543c9814c8317133c49e4123824602ec49e841f0b9d048e49783cf0cae24ec41388db127a05a40738123007e10242ac8209007a11c4044c18b0111048e68c83c11586170c59b809f086624bc0e083cf0cae05bc3be81c5078e14f45e0879b051e24ec21887c518be24dc694893d196224d4624833f07ae1cd43d4854f0ab2327426b8cbd19a2)) (q (ReplayFast.packedGroup 6 0x161c01080c50f8a09fc1398447126e01d4267893e80eb07ac32f83a10b4606842ba81cf126a0fec2de4053874224fa015c40d0889008607380210122004407989350fb2031449785830b0e043c22381f90382107c498817907b617a402c8502805303141fd808b0bc609744998583021e036c20f802a80431f7401083fb06b2048c49d8419005203cc04887df0fa20044497809900e900a611484128043008405780b1019a12ec38188ef0b610086008892f019a12ec073858301aa014c01783f5099e1a5c498893f0db20d040bc8029013a107c1f083ed0192110c0fb81fd08f2008419340538552014c49d40e789a624ca06ac0f30fba09642c3893b0906159c09140c981aa0d22029c0910fbe1f44008892f0a0203cc49a889f03b613ac03a8123012224d404580cd11e201041b883ef09761f740628011125e0fec1ac826101ce036c191838d04da09ac131893302420eec1de85850ace0d2c26584cf04b6079423c89490322235406480230612074c49880530bd224dc2718759032e0d5a03ac4cf00e903ce2c282588123033425d87dd002224bc1ff84cf127e23c44f68413092224ec46c817d011610e4092829905520a941b8823301e608cc09a8091073607c411340f38416083c12e84791266069c01180f3001e1614498800d05b21162092c3ff018a0382079c0c50b06165449940e1821e1a22068c25d033d033626780cd0fba139449f85850b0e0b42066c4d31265032e2f680cc8183043c34640118022134c49940ab8922106406885a48143099c09c83b109061be204bc66305b901be096812b07bd00de49b847d006d00ce04b8235097613e2008c0c1083e02ec267893f00de24c413384d3002202841fd83590116163c05580cb0f261e2c3ca87dd0b4213743bc81790d5600cc259893a8197133c0608412806702ec13383fb0116163c20f8359013a1d8c23c80330f7902fe25c81428157022c133809d127e0ec449d82db0ba6068400e842681430dc4008817104ce02ec49f83ef0efe104c158865f0cc6199405f80a1127e107c3bf8413017e1994331809d085202ac419868509be03cc25d83ac815724fc3bf841f06e2004409284130562022c133809d0742069c0cc8137042a02ac05d80e08157110449d86c30eae12341ac40a1926a11ac1ff803f021a028449a803f08d60ac449f814710660bf426f893709760b342258233063902861d081a70332064c26180a1015604cc24c8226817f16d449d401383d6197c2274011927e00443bf84130196022a008c01306da0dc42698267013a107c05d893f00de24c41fd808b1276163c0f7801100021e2c3ca87dd03c2168422080bf0cae13840f6836a83df104c1d882db0ba607bc1c740cb8efe099c1f783b104ce027420f80bb07f6163c16d85d30342166415d84990ddd004e1b6801300020dc4269809d083e02ec49f806f126207ac49d84b305621e2c3ca87d50fba08f41d682090b42085c05789370196091445983968183133c49f893b092202ec46d808b11b2099c1fd83590df20c8c08b857e80df01bc267893e8063030401842b183d607a420942698032005c06b423d8d5e14dc22640bf842a115409b82db084a0664057839080df01bc1f680bf04ce022c49d83fb0176107c267809d0b1e09a411e84a5084d09a604e827f005e099c045893b088202cc0d0813905ce124410540bf817e197c47883ed052200bc133808b07f602ec2c7838d05b604e437c40bf8cbe23c43bf84cf050e24ea037c93b00de07a40f584f280df01bc267893b0dea24fc279878b005a198c33283a1098215c4122406f80de09a449d406f927600bc133808b08aa0ac426780bf06220d9c03742b1805e24dc17b808b0cfe099c17a8199099e0c441fd82b107e60e2402786c1015e0f2a134c491099e00761a7893e8037005400d801d00c9038e12e826880c324d4171862880bb017403080e2822f1bec08b8418801322c400443ab919e24fa1aec78b127d0d361a6893f052210d41c6434f8f1610521a6c4a306ba0e3217fc93b104e1d3208fc93f09be096c0f58119897623c417240cd970a033206bc4050232047c06b40698b7201a2066c3ab019a0fda150c64d0215095612a893e853f24fc3ca866509c901f649f882706f60fec03e84df0ae210e2126c6610b5e09341ea425591e210720c6c93f0cbe23c43bf82868147028c048821282cf24f412a88f10cbe059c09c82910df1059e0c68931125e17a4355865f093e059c06285b284ab0954413893a84ab0954267893c84ab23c4255893a82cf059c413893a8433159c3ca8286833f09b4133819e82cf23c432f8381031a24c4045829f02ce097412a864882cf0634498829f11e2197c1c081670bd224bc09c86f882cf197c0c689310cea0a7c04588f107021aac27184ff04320dec3b2810302cd0a7e32f88f107ea10342eb867509d21e4c3ca837b0cde168414f424381460244105418d831a015c21187a2831b197c017808b031a1ab42c1822111e2090c148c34f0701090e11982110416078c09c8077125d063649e83fb005e022c356865f11e216cc1ac84d3099e031426584c90442169c497845f027214ec23284d9070206341c6422184da0974283419f8db224ba0c6c243041500d60cf857d006905ee5c285c3017a17f41488b49126224bc59a84d50d22) (ReplayFast.packedGroup 6 0x12c0bf41538bae150449f405f9276017c49f41438bd205da01ac6c9006904ce07e816c822f022c08b893e812f24cc04b893e825b20ac30f412b896a12cc49f4127881a138449f411986d20462092c40d05f224fa07fc06d01fe24fa091c3f5068224fa090c3f50cf624fa08ec1df00f1046e1fb807882330aa43cc839082270754025816882130bfc49f4013802624fa083c167127d041610c893e804b009449f40fd91e224fa004c009127d025604a893e81e70b8449f4045808a24fa078c2ad127d03b60e7893e81cf13b449f40e387f224fa06ec439127d036e263893e81af151c49f40d5876e24fa067c419127d00b6016893e819b10ec49f40c9857a24fa062c2fd127d030e375893e817b1bec49f40b7860224fa05ac543127d02c6322893e815f19a449f40ad8d3e24fa055c22b127d029e363893e80f701ec49f40a58b5224fa04fc42b127d02663c9893e812320bc49f408d8f2a24fa043c8bb127d021645c893e80fb199449f40758efe24fa039c827127d01c646a893e80df198c49f406b889e0adc04e844103420ad404286d080cf134c49e404b899e24f201ec0b50b8100c607e83fb070e046c078832c80572cd45a48ab1019d00a615786c4804b24cc32f86ab008500660f581e909e5003e0128021002224bc01484d307de132c49984cf001e07ac33286630d92006405d841f04fe044c13984470822168c02c802b12760fec03a85f1021210fc0208935090e16f423184670efe0cc42394019804a134c499800f0cc6199436480190efe24ec01883a10ace1bc41a84031802224bc010802509a60fbc49984cf001e198c33286c9101e00643bf82ab0802102c3f187e900aa17c429181090ad2010449d83d108e60b541e988e700d61a7a00cc35907f600a42698933004a003c33186650d9207ac0108011125e24ec00c81bf0646021c172811909220aa425c882705fa0bfc0aa85f10a11006649d8359005e022c1fd880f09a624cc012800f0cc6199436481eb09960dc41f78021002224bc018806f0922346449d83c1005e022c1fd8c9d0052134c4998025001e198c33286c9099e004459a8205170a02f424a818b17821e6c1478403173200844978431003a32c400c84bb097201f469485f10a5e148c0848935189601042de83d705ae071c0ec85bb0e5a0cf419f828d0ab605fc0ea8169079e1c6417581c504360bb45a58457064d006649d80250052134c499800f03d6132c01e804b0052134c008892f004a006400b84a9094e022c1fd8933001e198c33286c903d6132c1f780210f260dec2ce852f0a46042449a8041023a02742d6815304020c3406b84688097012c25484a706b2022c1fd86630cca1b241f782310402019c1d081cf0ae224d40f984630395012e2d6809c807b0fec01484d312660094007866303d60044497803d06f614bc49a85bd0882012a01ec02500620fec00781eb0052134c4998011125e01c401280290952129c1ac808b07f6003c0f584cb06e20fbc00081cf0ae2066449a839100e616f401e83b9038607742208135053a05842348127062501c61d0852f126a16f4220804a80df0e341c483bd07760ee415482fd0be214bc2918109126a01041e481990d1e068408e846908960c3c08282d480cf0fec0108011125e17c42978523021224d43608041061a09a4234404b8b5a0272018c35907f600a42698933004a003c331866503d6133c0d380310ace0e841bd804b0922129c25482fb039e15c449a839105de16f41dc84630ae605b2025c08b0ae20e22007c4cf001e0c6449d400f804a24ec41384cf005e00a4269893306b2022c1fd8025002224bc01082770b4e132c1f7893b0096005c00f8233028202ec04e84c905ce089437d843909760e640e481c305520a7c3e687930b3a0b4c06e846f001e1abc07681ac801f003c24780ab0ade0e8c49a404b899e07d41ac83fb07ce027421382b7014e1454343402b81760adc0834029804a00444978029005613442bd865f00ed00ae2ef8025005224ec4788021002224bc32f86ad00ee0a1c11080c30fb61e4c3ca83fb01161674237842f0ee500a6012893b099e00bc2b0865f002224bc010827f0176012c478818d050e1f6c3c9879507f6022c2ce849f01c61aac23787930f2a167432f88f1085e0d34148837b05b6042402c80a4804b133c49f40218042160c26989328043133c49d8259004200940c18587127e0e84331865f005607ac3ef83fb06b2022c0148067127e159c46c86d704720d82033c01d09221bec08b8323073e0d2a012c0990c121f7412c893b0b0e00840c184cf03022e14201809116921a0c5e08011166a24bc49884d515862ac449f865f173200142b383a1013e05bc01282050866019c3cd808d078e062c14785211a320fbc04e841f0fbe1f641ac83b509961324037807106be0cfc14680ad0de202dc28882a90dae072c231817503f60d141d240ad966a24bc26a8005126e318430d82b91a520e1421880ac813318243ee82591276161c0108183099e06045c2840301222d243418bc100222cd4497893109aa2b0c558893f0cbe2e6400283a1013e05bc01282050866019c3cd808d078e062c14785211a32027420f8cb1126a31241158007075e0d6413282170de20e7419f84cb099219446308cb905d60a34037807104de0a52048c93b04b2))) (q (q (ReplayFast.packedGroup 6 0x24f400789370262015c024804f127a003c49b8011125e0d641fd808b08361214265837107de134c0108029126a1b1439f82f3042e017c49e800f126e106c39f8217002224bc1ac83fb090a008449d85ef0be205f42f4808b009e00a449a80730156047c029805080bf24ec039889f0156017c3e2802f0282018c135825104fe0c12031c05b0332069c029828500a1017e16d81a1023e046405e81bf0f9a1f6c0b2810900bd014613b81aa809f014449b841b012624f4008892f00a224dc17a81c109a600840278485127600a449a873f064a085c03180ab03621abc2f483fd012e029a049c051126e013c49e8077926e12141b8841b02dd0146007893c809324ec024817701fa073c04680990b3a00a449a893d025a05f413f811100a201240bb893d09a601da028c05100b2108c04e86b680a3003c49b4049927a00444974029881200a4007893c807f1024045860f00a20a94347803c804700bc163845d0265000e01489371262008c497893d04b224ec0398093000601d40c2818f02fe019c25d803e800724dc01489310036008c04982af125e24f412c893b01e217a4045804902fa065c1dd82db056e01842c580030a1a122a024c937005224c400d8093013624ea01fc09d084617a404583ad057e0adc0d0803f0091026e0458073127a0964011892f0bd2108c04e860f01ba120c00e819309760eb415f82b7034200fc05c804987d201242c582068127174c1df4023802224f200dc93b126e24f4006825900a2008c0bd812503861244152801b0d1e00f200dc073127a096449b800d00a2008c0bd81c301160a9c15281250922006c15b81df126e00a4498893d001a0b8c12c8423013a00f428a813703420abc2f483e9009201342c581d7043a081c1d4828880a311e41524023813a24dc2118029126224f400682590046022c15382a5056e00f428a8137034217a405c83e9009201342c58383036e081a01fc17909ea1abc026860a804701cc00f8937127a003449b8029126224f412c8107054a08cc04e842305520b8c01e8137027a04d42f480ff045a089c1078213084205e4011808b046609640bc827901ea03ac2ec809b033206ec09b813d026a048c2f48227041e081c25d8491015e064a011c4b106ee0df422b825300460c6c1d94023926e041c0458233013a108c3628333060601b42108347125e17a4011828304ea039430e84a7096202a41b14023802e1adc041845701450036011800c807b06641ad8604805324dc02b827f007a24f4028825905c612143dd842309ee0bcc22084790166024c014403d927a24ec067803f0079024e08385a28037097412b81e30036114a01fc93700a200fc136825d06b609640d785e907061f1201fc25906e6072c045805104fe00bc1ad814503ca016c39b8937090a015c014403d926e1214171827f00ae24bc0c4813708d600fc1338139062a022c19782af056e00f4049810d0846034c07b8100819f01fc0f781ed03de074c49d80fd02ee01cc067817083a709fc49b893d07220b8c242893b019e027427b81d305b507be12c893c83db24dc2118057127a0144242805505e604dc0cc41e985920f1c1f882e883c30d7c0b541df80720b3a0b0c03902c1047e01c811e81e700e4079410980720422009c0390025028601c80a0820f00e408341dd80720a7a00ec0390039076e01c825483ab00e400e41058072041208bc039022d025e01c8096804b00e401240fd807203f2004c0390011025601c809480bf00e402f41d380720b9c49f41d180720dba0e7c039050d072e01c8240829b00e40a640238072008a099c0390265011601c804481e300e407840ed807203b2073c03901cd038e01c80e281bb00e406e40db8072036a0e1c0390829035e01c80d6836700e427941858072061206ac03901a9033e01c80ce835b00e4149893e833f00e41ca40ff807203fa0a9c03902a5067601c8318805b00e401640cd807203320cbc039071624fa0c9c03905f5064601c84f0819300e406441238072048a062c0390189063e01c86c2831b00e420940bd807202f205bc039016d062e01c8706816b00e405a40b1807202c2057c039015d02b601c80ac815700e4055412180720482053c039014d01ee01c807a814b00e4052418380720e4a0c0c039094905fe01c8472813f00e404f417d80720dfa029c03900a5026601c8098812300e4048417b80720d72046c0390119021e01c8086810b00e4042417780720dd203ec03900f901d601c807482eb00e41d54073807201ca038c03900e105c601c84e880df00e403740fb8072111207bc0f701f60c820b7c2f308e905b6003839c82d7063c044415b925e0cdc24581030671043e20b871703a1032e6308b851692002c658817b05020a3c2c883c502b60a82001c04d07d2000c24e404b833a06cc124804a8073133c49e4027970a009c06540038072043c00141699a321b8c146814f9a5224ec68c8431029d059e0088cd882c30fd4499802f126201b415980ed0d71022664e83c10111057e59a82ec82ab2e640af414b8d2a052c1ab8206823f0b6c0d080bd023d05464978b35040a153449884d516920bb41a982c0825f04bc17885aa805324dc171802881e70afc07981c9075904de4978267026e05aa0a7c55b07ca012a050c08b014224fa089c151096a053c49f404b8226) (ReplayFast.packedGroup 6 0x3740c681ad02fa044439080590c15000e49e8021000624d420480011276006c06e818c800724f449a8937001a0024036808b0812000449d800f12620dcc0bd808d013201fc2d082d300e6000c02d803f033202dc1628652801300040ce893a800f2e140078150800303ec022800f126224bc0bb8015000e24d449b893d001a005c02980010bd207ac0458409007a000c119805b027a15e413680210c25001e49e8021008a24bc49d800f126201f403786c9002e014c0c180fb02ee100c5a48b85043e12545cc8b35040a15342dd824f09aa00243048ac300560054625819b126a079c14785210bd207ac68c893d07fe004c2b180bb193a0934044801f09a62f0401781c503d20a3455880e1000e14cc14b814f003a16f4035401f8536134c0184013802a312c07d8045001e24c449784d500121824561802b169224f4009829b09a600c2009cab10025007600b8053127601f40c1806f02fa12ec0c9857101b9004e022892f001e24c407d817708062d245c2821f092a2e6459a82050a9a16ec12784d500121824561802b002a312c0cd81e7051e148468c893d05be0ebc0b5833f051a134c5e080070652007400a89350972004c04580de803b053c175401781f605dc201800f16922e1410f8495173201144978b35040a15342dd824f126213540048609158600ac00a8c4b033624d40f3828f0a4217a4037807d03d6346449e81a70b0e005c49b8c5f0d921d842f68ab100820b7c1aa816b003a0a3400f800f1262005c1ec401f813a2e64304840315620b7c49b837109a62f0408a8329083e02ec21b82eb029e184c0a4401d8c120b7c174839d003a045200bc0fb02ee100c0078b49170a087c24a8b99008a24bc59a82050a9a16ec127893109aa00243048ac300560054625819b126a24f425f8ab105be0a6c1af801705d20e7400384d31781005e00b802d01f605dc201800f16922e1410f8495173201144978b35040a15342dd824f126213540048609158600ac00a8c4b0336079c1478521126a12fc2c3807d00de005c3648ab105be0a6c0f08d19051a0ffc29386090806135416f81470116186c097814f04ba0bac5e0816c803b134c5e04017802a24d425f858701f605dc201800f16922e1410f8495173201144978b35040a15342dd824f126213540048609158600ac625819b03ce0a3c29085e903d6346449e8c610bda0d7c0f0801d067e005c146814f09a60bac017866d073900760bd81a7002a24d407d893b00e606440c78023092200fa00bc42305c611f409d84b9059608ec01b8159063e0cac07a806b050609d42e983cd080d0056022892f1276003c498801d008a24bc00a893b00e6227c03e806f0852003c49885e903d6035c30d8163032207441ee85870a1a1244038808f002d007649b80ed06f2014a00ac93b008a24bc44f807d00de10a400789310bd201cc00a86b900a6143400e807501621f9c3708181029a019c07381950e7a061c0a5401d801201bc00a86b9001e24c4022892f00a6133449b842318c201f421480a500b2143449d8073113e2d240bb81e701f62e1410f849508062e6459a82050a9a16ec127828f09aa1824561802b0a4217a40f58c9d0216022400e817b011e06440e883dd092201c400b401d9a320cfc0d2828d005e053c08d82ea802f0e9c0ad4015801e24c449d80fb008a24bc26a80090c1205dc2018ac300562d245c2821f092a2e6459a82050a9a16ec1278d19127a1b5405580ed0b8e005c6308c9d0216032c19f828d029e0bac269802f023500260078931008a24bc2f4806f00fa07ac49d858308ae0054214806907fa227c04c80910daa02ac3018009003a02144278246803b054c0c9810301c605d40388873018d005e49d8181109e02b200ac00f01f601144978935126217a422b81eb002a005c00f8233014605dc0f5801d01d203bc116401d81061024045800f1262011449785e904f203e42ec8382802b00d449e893505c6102400e836501f6022c0078931008a24bc2f484570d5e07ac0da8033002a01842258039010e008c154800f1262011449785e908ae160c037807d12761b242948571025e031201cc93d08ce118c23682a9066a003c4988045125e17a449d8073081207ac07d8457011607540ab824b0206188c087820d046e0ddc25b86bc806724d4204874f0342019408181bf09220354185807a803b24d401a893b007600cc153813101b60072019c00f12621abc022892f0bd206d449d8073081203ec045845703d61d3c0d08065020606fc24880d503aa0b6c0198039018500ce1ac8032806b003c4988045125e17a4037807d126e1b2440780490082147c01a4049801e24c449a84090116011449785e908ae0c9a022c011127900c649785e9004a00be49784d5170a2f040af821a8053003c498893d02ce0084090892e80471024001401983d6078c2d3400f927624f40248029126a003c008892f008a012400e8029127a012449a800f09a600bc008892f0032022c2c1817b009e12440118491009200a449a893d002224bc02a83fb05ea121400c802f0116013c088805900a2110408b83e30061008e01183fb06b2045a011c441042209b404f802300fa058a022c937008a14bc02981b28047008c0e740518422057413684ee801f24f43e2800f126d012649e800f126e012403b80568093)) (q (ReplayFast.packedGroup 5 0x24c40028009002224f2004c02f09a624f2002cc9d0026022c00a800f16922e1410f84951732100c00580090006000449d8931037a16ec127828f078e14841268089000a2b0c35783fb044201cc145817d090602ec1ac80d8800b000c64e83c7049a2ac4304808b080600240008d19127600140d98016800b004c5c280011a3224ec0078b49126224f40d9833f051a05a40a7816705d624bc59a811d09a613545e08004802f32c430d833f078212e403c828d05d632e402581b90a62037c12f4015804224f2009c003127605840078931127a0484008892e8013003c498893d0012004c004800302c224ea009c121002224ba004c00900ea022c0bd83c10132003c498808d0b4232746588b49170a087c2498003000224f400980211279004e16980130d561abc1fa849515862f0415180bf0b861e6c10181550a42076400a8099011a000c49d800f126203c40be86c9099a149c49a8409025d00564978b3702ce1a440b4821b07860cfa009c009001e24c404e82330116026404685a1000224ec169804303c6028c3248491025608bc390400d81fa02d427d83810101002649d8001039e03f425d800f1262022c006800902f2273c1698073013a120c1218222801b008449e40099276000403982210116120c0508649003224ba001c013000224ec49b81b30846003c498809d001a0eb40938b49170a087c24a807301e6072404a81c70132044c2d083eb00e205d40018009004224f2004c3f500860a8c00486a50d621552006c0011276000c49b893d042e0b140558017001a0084390400d800624ec10b80ab126e0004162801701760054249800f1262004c5a483f504f60a8c11f85970ea60c5c63a8009800224ec006819d193a06cc1e08cb118c2003c5a4801303ce002462485390a9607645cc89371a3224f45e0879b0e6a198419f8169051a059c014814f125e057c01382ea802f24ec000800f126224f42f485f50bee1684497817d0352011c166818d08f2033200ac93b000206cc04e8073126e108c07982b70a2a068419d80c10b061c82009c93b000201cc0048003126e003c49880fd0d56041c0e581db03ba026404585a101a214ac00982bf0d4e0adc41d8839106e103c0648429039a14d2009c9370002003c49886ab1276072c04c807301fa07742d0852b01a2022c0c5810703660274211893d0ca60ecc009812905b60094026833b03ae09c413e834305860172009c00f1262000449d80fd039e067c0688099011a0dcc2c38105028607fc497400d926e000449d81b30c350026004802112790026045893b000210240018937001e24c40d1892f0bd203c41698327060e) (ReplayFast.packedGroup 2 0x24f405d8711127a177c00980011276003c498800501fa073c04680990b42001c49d8001000a03f40e7808d001e0264001813f02e5001e082800d02f9001604580050b0e003c49885f70002000c38d876100820b4c1fd8326800b000449d8005002624f40088006800b0674009800f1692)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40004800000000000000000100000000800001008a0000000a00000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40004800000000000000000100000000800001008a0000000a00000a0000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40004800000000000000000100000000800001008a0000000a00000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 53, 55, 85, 87, 91, 100, 123, 156, 231, 234, 250] 0x40004800000000000000000100000000800001008a0000000a00000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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
    exact (j7.mp hpred)
