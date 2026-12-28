import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x18bf102ae)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xbe15c23817) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de39c71867)) (.fork (leaf 0xfa1d439865) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1b22644a889) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d63346588b)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x10e1ed)) (.fork (leaf 0x14624c41803) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f636c4d85b)) (.fork (leaf 0xe21b43282d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1aa33462845)) (.fork (leaf 0xba16c2981b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1021e43a869) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be3646b897)) (.fork (leaf 0x1d21a432829) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x2023c460881)) (.fork (leaf 0x1422744c821) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1de33c6588f)) (.fork (leaf 0xe61ac33863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x11218f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023846c8d1)) (.fork (leaf 0xee1d439833) (leaf 0x131832))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ea2e45a835) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 62 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1b21642b855) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf21dc39837) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe17c2781f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023c4778d1)) (.fork (leaf 0x19a2b44888d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba3344e85d)) (.fork (leaf 0xde1ac2782f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762d4598a3) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1181c7)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021f43d85d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1c23646a859)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xea1a432825) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e2644b893) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e639c718a3)) (.fork (leaf 0xf61cc29833) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722dc5a899) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2bd)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1de39c53867)) (.fork (leaf 0xfa1d432855) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1b635469893)) (.fork (leaf 0x1ce1dc33827) (leaf 0x12781e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d636c6588b)) (.fork (leaf 0xbe16c2b81f) (leaf 0xc658523e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1922a444809) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21bc3384f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x13a2540e815)) (.fork (leaf 0x17a2b44682d) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ce33c638c3)) (.fork (leaf 0xf617c2d81b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f63ac5586b)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d61b43582b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x5702e)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1de37c6788f)) (.fork (leaf 0xd219431845) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1a224446889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1d6394718a3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xa213c2684b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(start h 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1aa334628c3)) (.fork (leaf 0x1b21642b819) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1d239c64869)) (.fork (leaf 0xfe1dc33857) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21a433849) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x2023fc778df)) (.fork (leaf 0x14227c4d897) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de344678c7)) (.fork (leaf 0xce19431843) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee3cc71873)) (.fork (leaf 0x19e27c4888f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x108a0f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe615429843) (leaf 0xde19c17827)) (.fork (leaf 0x1762dc59833) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x19e334658c3)) (.fork (leaf 0x1ba1742d81d) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be36c6989b)) (.fork (leaf 0xe21b43584d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x14620c11803)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ca1d432845) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x10d197) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x2023f44087d)) (.fork (leaf 0x1722dc4c839) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2b5)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xea1cc32835) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17627c4e89b) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b633c6588b)) (.fork (leaf 0xc217c2b81f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x15224444809) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1b42682d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xde13c1780f)) (.fork (leaf 0x1da2b45582d) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1151c5)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1021e42c839) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xf61b43584b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be33c6388f)) (.fork (leaf 0xe619c31823) (leaf 0x123816))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x12223c46889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61d439853) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xea1942a845)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 2 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1c634c61883)) (.fork (leaf 0xf21642b849) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfe1dc39837) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xd219c32829) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x13a26c4681d) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021842c851) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xda19416825)) (.fork (leaf 0x1e62d459893) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a232462889)) (.fork (leaf 0xfa1742d855) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be3746d89b)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12c828))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722a453889) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1a233c66891)) (.fork (leaf 0x1ca1a432825) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da39471865)) (.fork (leaf 0x1e61cc31833) (leaf 0x10c611266))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xee1cc33863)) (.fork (leaf 0x1822e45b899) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xc21642b855) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x720d419825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ea1d432855) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17627c4d88b) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da3446684d)) (.fork (leaf 0xbe15c2781f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x114a27)) (.fork (leaf 0x15623c45883) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xde1ac3384f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622b448831) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1b61ec2d853) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1f61ec3985b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d61ec3786b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x6704e)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xea1b434865) (leaf 0x124818))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1d639c718c3)) (.fork (leaf 0x1e61dc39833) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ca31461845)) (.fork (leaf 0xf21642a819) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d239464869)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21a432849) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x2023fc60881)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be3446788f)) (.fork (leaf 0xd619431843) (leaf 0x122814))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1e638c59873)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1101df)) (.fork (leaf 0x1021c434851) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1622b41882d)) (.fork (leaf 0x1e62ec59893) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ba1742a84d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x20220438841) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b634c6589b)) (.fork (leaf 0xda1ac3282d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x15222414809)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c234466851)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1422644b889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10e615428))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2ec5589b) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x18ff1862e)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xee15c23817) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ce38c63867)) (.fork (leaf 0xfa1d439835) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xde1a433827) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1b22e44c889) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d633c658c3)) (.fork (leaf 0xc217c2d857) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e23bc758e7)) (.fork (leaf 0x18628c41803) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xda1942682d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622b45588d) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xf61742d84b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1021e434859) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee35c69857)) (.fork (leaf 0x1d61bc3686b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x5)) (.fork (leaf 0x1c629c51883) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x19e32c4784f)) (.fork (leaf 0xd619c31823) (leaf 0xd259d338))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x11518f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x105603262))) (.fork (.fork (leaf 0xba15429845) (leaf 0xba15426845)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1a631461883)) (.fork (leaf 0xc21642b819) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xfe1dc39867) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b2354698c5)) (.fork (leaf 0xf21a433865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x10ea1b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021842e859) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x2023c4748d1)) (.fork (leaf 0x15a2744680d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfe1bc3382f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x14227c1081f)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a232463889)) (.fork (leaf 0xc21742d81d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1021f43a83d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1f23646a859)) (.fork (leaf 0xf61ac2582b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2402803004003004)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c2344678cd)) (.fork (leaf 0xd219422825) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1e61ec39833) (leaf 0x133836))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xd219c32863)) (.fork (leaf 0x1722dc5a839) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x63e)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee39c63867)) (.fork (leaf 0xfa1d42a835) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e6354698c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3ec798db)) (.fork (leaf 0x17627c4d893) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1da344668c5)) (.fork (leaf 0xfe17c2d81f) (leaf 0xc758723e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x13623445883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba36c6685d)) (.fork (leaf 0xe21bc2782f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ce35c638c3)) (.fork (leaf 0xb614c2581b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf61bc3584b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x5d03a)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1de33c4784f)) (.fork (leaf 0xca18c22825) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1e6394718a3)) (.fork (leaf 0xee1cc29833) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xda1ac2684b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(finish h)⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19a31461845)) (.fork (leaf 0xf21642a849) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1e23a472869)) (.fork (leaf 0xee19c2b837) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21a432829) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023fc78881)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a233c6384f)) (.fork (leaf 0x1c619c32863) (leaf 0xced96242))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ee3cc59873)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1021c437851) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x620bc1682b)) (.fork (leaf 0x1e62dc59893) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1d633c668cb)) (.fork (leaf 0xc21742681d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f637c6d89b)) (.fork (leaf 0xfa1b435865) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12222408809)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a233464851)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x114197) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea39462865)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722d44c839) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2b9)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1de39c638a7)) (.fork (leaf 0xea1cc2a835) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1762744d893) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d633c6584b)) (.fork (leaf 0xbe16c2b84f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x15226444809) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xe21bc3584f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x7a0d40e815)) (.fork (leaf 0x17a2b45288d) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce33c648c7)) (.fork (leaf 0xf617c2d84b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d638c6586b)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1be35c4b857)) (.fork (leaf 0x1d61ec3686b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x4e01c)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1de33c6388f)) (.fork (leaf 0xe61ac31843) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16224447889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf61dc39853) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xde19c27847)) (.fork (leaf 0x16e29c4b837) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x19a324628c3)) (.fork (leaf 0xf21642b819) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1d239c728a9)) (.fork (leaf 0xee1cc33837) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba35462895)) (.fork (leaf 0xe21a433849) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x10614b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13a2544681d) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xd619c32863) (leaf 0x121892))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ea3cc71873)) (.fork (leaf 0x10f18d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xea1941a825)) (.fork (leaf 0x1762dc59893) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d234464889)) (.fork (leaf 0xba16c2681d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1021fc3d85f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11620c05803)) (.fork (leaf 0x1722a452889) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1a233c64851)) (.fork (leaf 0x1ca1b432845) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16e27c4b817) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da3a472865)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x2023c440871)) (.fork (leaf 0x1722dc54839) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xf21642b855) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf21dc39867) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e635c698c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1da3346288d)) (.fork (leaf 0xfe17c2b81f) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023c4778ed)) (.fork (leaf 0x19a2b44688b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba3546685d)) (.fork (leaf 0x1de1bc35867) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0x4207c0e81b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021f43d875) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c23646b859)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x73066)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xda1a432825) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1aa2744a815) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1d639c71863)) (.fork (leaf 0xf61cc31833) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xb215c2a853)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca334648c5)) (.fork (leaf 0x1b617c2e85b) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1de3b4758ab)) (.fork (leaf 0x106a0b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1d21e434865) (leaf 0x129822))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023e478881)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de3446788f)) (.fork (leaf 0xe619431843) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x10d18f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x2023846f8d9)) (.fork (leaf 0x1021c428831) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1d636c668cb)) (.fork (leaf 0x1ba1742a81d) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14622c41803) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1b43582d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d62b45588b) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e234466851)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12689c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1b22644b889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xf21d439855) (leaf 0x1348b8))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2ec5589b) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x18c7112ae)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ae17c2b847) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee39c71867)) (.fork (leaf 0xfa1d439855) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1101d1)) (.fork (leaf 0xde1a433863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x112a23)) (.fork (leaf 0x1722844c889) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b633c658c3)) (.fork (leaf 0x10815d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1161ed)) (.fork (leaf 0x18624c41803) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1b43282d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xda1341680d)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1b61742d853) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1021e43a839) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ae34c63857)) (.fork (leaf 0xf61bc3686b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x20238460881)) (.fork (leaf 0x15629c51883) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de33c6584f)) (.fork (leaf 0xd619c31843) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x11318f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf61d439853) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x20230440841)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x18e31461883)) (.fork (leaf 0xc21642b849) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf21dc33857) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e636c69893)) (.fork (leaf 0xe21a433865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021842f851) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023c4768d1)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1de1bc3584f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1422741081d)) (.fork (leaf 0x1762d459893) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x19231c62889)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1021f43d83d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b235464859)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2dc53827) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ca1d434865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16e27c4c897) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1e61ec39853) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x20238440861)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2bf)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ee39c638a7)) (.fork (leaf 0xfa1d432835) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1b635469853)) (.fork (leaf 0x1ce19c23827) (leaf 0x12789e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1762744d81b) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1d636c6584b)) (.fork (leaf 0xbe16c2781f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1de39c6786f)) (.fork (leaf 0x11e23445883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba36c6689d)) (.fork (leaf 0xe21bc3382f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc214426811) (leaf 0xea1541a815)) (.fork (leaf 0x1da2f45682d) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19e31c61847)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xb6565234))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d632c5586b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d61bc35863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x5b036)) (.fork (leaf 0x16a2b4548a5) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de37c6784f)) (.fork (leaf 0xda19431845) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13625c49883) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61dc39863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xba16c2684b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(start h 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ca334628c3)) (.fork (leaf 0xc21642a849) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1d239c54869)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21a433829) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c4d81f) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233c6388f)) (.fork (leaf 0xce19431823) (leaf 0xce595242))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3cc69873)) (.fork (leaf 0x19e27c4780f) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021c437869) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe615429813) (leaf 0xee19c1b827)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b633c668cb)) (.fork (leaf 0xc21742a81d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1021fc3783f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be36c6985b)) (.fork (leaf 0xe21b43582d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x18620c21803)) (.fork (leaf 0x1762b4558a3) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ca1d432825) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x105147) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x111197) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3b472865)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10de14266))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722d454839) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2b7)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ea1d439865) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce19c31847) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1b627c4e89b) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d633c6588b)) (.fork (leaf 0xc217c2781f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x19224444809) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xe21bc35867) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x420740c815)) (.fork (leaf 0x17a2c45688d) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ce324638c3)) (.fork (leaf 0x1b617c2d853) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de3ac5586b)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf61b43582b) (leaf 0x12a824))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x87)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1c61cc33863) (leaf 0x123896))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x14224447889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ce394718a3)) (.fork (leaf 0xf61dc39863) (leaf 0x106605262))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xbe15c27847)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1b21642b849) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1d239c728c9)) (.fork (leaf 0xee1cc33857) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1d21a433865) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x2023f4768dd)) (.fork (leaf 0x1422744681d) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x121812))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3d479873)) (.fork (leaf 0x10e18d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1de1bc3382f) (leaf 0x130830))) (.fork (.fork (leaf 0xb615429843) (leaf 0x15a29416825)) (.fork (leaf 0x1762dc598a3) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b234464889)) (.fork (leaf 0xba16c2a81d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1021fc3d86f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d22a453889) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1a233c66851)) (.fork (leaf 0x1ca1d436865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1e61cc29833) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xf61cc35863)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xb215c2a849) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ea1d432835) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b635c69893)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1da374668c5)) (.fork (leaf 0x1be17c2b84f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1161ef)) (.fork (leaf 0x19a2744688b) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba3546689d)) (.fork (leaf 0xde1ac3382f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xee15c1b817)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ce33c63847)) (.fork (leaf 0x1b616c2981b) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1f61ec3585b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12b826))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x6a054)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xda1a432845) (leaf 0x124898))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1d639c718a3)) (.fork (leaf 0xf61cc31853) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1a233c2884f)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1aa334648c5)) (.fork (leaf 0xf617c2e85b) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1d239454869)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21a432829) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x2023f478881)) (.fork (leaf 0x1be27c4d81f) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1be3446784f)) (.fork (leaf 0xd619431823) (leaf 0x122894))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x116a2b)) (.fork (leaf 0x1021c434831) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x720dc1a833)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d6334658c3)) (.fork (leaf 0xfa1742a81d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1da394668ad)) (.fork (leaf 0x12622c41803) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1b634c6585b)) (.fork (leaf 0xfa1b43584d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x19222424809)) (.fork (leaf 0x1762b45582b) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e234466891)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12681c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722644b889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1de3a473867)) (.fork (leaf 0xf21d439865) (leaf 0x134838))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1ea3545a895)) (.fork (leaf 0x17e2ec5989b) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2b3)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ae15c23817) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ce38c53867)) (.fork (leaf 0xea1cc32855) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ae354698c3)) (.fork (leaf 0xde19c31847) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023e4748d9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d636c678cb)) (.fork (leaf 0xc217c2d81f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13224444809) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1da1b43284d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe214427811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15a2ac4682d) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x10e1c5)) (.fork (leaf 0x1b61742d84b) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1021e434839) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1d61b435863) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x85)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1de37c678c7)) (.fork (leaf 0xe619c31843) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x11718f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61d439863) (leaf 0x105e04262))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xda19426845)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c631461883)) (.fork (leaf 0x1b21842c857) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfe1dc39857) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xd219c32849) (leaf 0x128820))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x110a1f)) (.fork (leaf 0x1422744d895) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021842e851) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19a2744680d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xde19c2782f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xae15429813) (leaf 0x7a0d416825)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b232463889)) (.fork (leaf 0xba16c2a84d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1021f43685d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b23544c859)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x640a813024043084)) (.fork (leaf 0x1111a7) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e2344678cd)) (.fork (leaf 0x1ca1a432845) (leaf 0x12581a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16e27c4b893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e63ac71863)) (.fork (leaf 0x1e61cc31853) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xea1cc32863)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ce31c53867)) (.fork (leaf 0xea1942a835) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b635c698c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f63cc758db)) (.fork (leaf 0x1b627c4d893) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ba3446684d)) (.fork (leaf 0xfe17c2b84f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1101ef)) (.fork (leaf 0x13623c45883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfe1bc35867) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbe15c0f817)) (.fork (leaf 0x1622b454831) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ae31c61847)) (.fork (leaf 0x1b616c2984b) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xf61cc3585b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61bc3582b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x6604c)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1ca19431845) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1e61dc39853) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xde1ac2784b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca354628c3)) (.fork (leaf 0x1b21642a849) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d21c434865) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2023fc70881)) (.fork (leaf 0x1be27c4d897) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de37c688cf)) (.fork (leaf 0xe61ac32863) (leaf 0xcf597242))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e638c69873)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1021c436869) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x19e3346588b)) (.fork (leaf 0xba1542681d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23b4668ad)) (.fork (leaf 0x2022043c871) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be36c4d85b)) (.fork (leaf 0xda1ac3284d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1322240c809)) (.fork (leaf 0x1762b45588b) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c234466891)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13225c4a889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10e615266))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2f45d89b) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2bb)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1de39c63867)) (.fork (leaf 0xf21d432835) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1762744d88b) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d636c658c3)) (.fork (leaf 0xfe17c2d857) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19226444809) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xe21bc3582f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe214426849) (leaf 0xba1540e815)) (.fork (leaf 0x1da2f4568a5) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1b617c2d84b) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1d638c5586b)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1d61b43584b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x4f01e)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1de33c6384f)) (.fork (leaf 0xe61ac31823) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1a224447889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1d6394718c3)) (.fork (leaf 0xf61dc39833) (leaf 0x107607262))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xee19c2b847)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1aa324628c3)) (.fork (leaf 0x1b21e42c857) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1d239c72869)) (.fork (leaf 0xee1cc2b837) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21a433829) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1be344678c7)) (.fork (leaf 0xe619c32863) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f63dc79873)) (.fork (leaf 0x19e2444788b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1be36c6789f)) (.fork (leaf 0x1de1bc2782f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb615429813) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1742d81d) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1021fc3d83f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xe21b435865) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12620c09803)) (.fork (leaf 0x1d22e454889) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1a233c48851)) (.fork (leaf 0x1ca1b432825) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10d613266))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x2023e440879)) (.fork (leaf 0x1f22e45b899) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x118a2f)) (.fork (leaf 0xb215c2a819) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21dc39857) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e635c69893)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1b627c4d81b) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da3346284d)) (.fork (leaf 0x1be17c2b81f) (leaf 0x120890))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023c4778e9)) (.fork (leaf 0x19a2744888d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x107151) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1111c7)) (.fork (leaf 0x1b616c2581b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021f43d86d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646b859)) (.fork (leaf 0x1d61ec35863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x79072)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ca1b434865) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61ec39863) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xee1cc2b853)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ca354668c5)) (.fork (leaf 0xf61742d853) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1de3b47586b)) (.fork (leaf 0x1021e43b839) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1d21a432849) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023e460881)) (.fork (leaf 0x14227c4e821) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1de3446784f)) (.fork (leaf 0xe619431823) (leaf 0xd159b244))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x11018f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023846f8d1)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1742681d) (leaf 0x11e88c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x18622c41803) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b632c4d85b)) (.fork (leaf 0xda1ac2682d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xba1340e80d)) (.fork (leaf 0x1d62ec558a3) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233448851)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722644a889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1d239c63867)) (.fork (leaf 0xf21d439835) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1762cc5589b) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28cc0a642dd853a048208dc121169d02be5a78b95023502b605680af169d0b6e7758efe85b33d4c0bb8f54859b3f7c16642d58fb62d4a169c71116a90b465ac85a106d106060c08fe8859b06047f342c185822d6a165c49b16b10b1e43e88a2858b17dc5de85ec85830f545e483d6857f2d442d0828885773e342958f8e83033f8c0c08fe4857316645ae4295923e0ae2127c17b049e0a5215cc91d02910ade5a987db182a1f4a14ac29516a50ad627d8bc909f90ace5aa8b190ef22002158c51b179e1472157cb530f5e2be43e842ad92420522155cb2110fa2962154c36d16b10a563d78294854f1c445a642a189ee13fc04a852702950a7e5a881790b3606f214acb5315f61f42148c1790a290a2e20f841b02950a260f28b508507277c4f0814884f712bc2fc4275931626145b5427387820f0c0a342718dbe1b6c5a680f904df0494093814a84d70efc1de814684cb0ecc1d8814684c7401480a41d383a6397a130c1d31cb909760e98e5a84b7074c72c425983a6395a0c3c1871ae909560c38d7284a7061c6b84251830e35ba126c1871ad905f60be8d66849705f46b2423d82fa358a11dc17d1ac108de0be8d5e8317062c6a442358316351a119c18b1a8908c60c58d42845f062c6a0422d801634e2115c1b519c5089e0da8ce0844306d466f421f836a337210ec10d198106be0d78cb0843306bc65741b18362328a0dcc1b11941063664981b9031a3212105c1b9190108165a386a884072d3c05581fd8932045a0f5cb590b32077e175836480ef01dc0a341dd82362d3a0edce711ce607561768b5883a7394c0008e54839b1f743ef87e10fc6053447b88fb16d506f60f08b50836f2d4402a8b588367021c03f41ad93c627940a441ab962e29520c7ccb91976025e36e809716b502be37680af16a5062e69e81691a7d05f66ad8d5d02f72d440bd817d16a61d8c5ae41899a962eac6a641879ad205b46b541858e262d52085cd291a4e33ec5d18cfc81ff344407f8d128017002c6918d111a26043c0058191036a348c0858cd319c633cc00581b5021a348c0858d251a12342c67d8cfd19de33840de8cd0821f2e84673410b9a2634446648b991995002e0e6810b036a33940c88cd70366331c0d78cb7021e061c0c4818b031e061400590132022311a005c00b18a906160c28c62831f06ac636418b831e31ea0c4c18b1915061e0c38c9a821f06b4654410b836a064408681af036233dc67c8ce719c6334c66a8cc91996330c6588ca3021606340c48c83190a31fc639810f18e1042e6498c8d191e042c0db41cd836a06440868d0d1a1e33ec67e81bb19e6338c66a81bd998232e45c88cba837733f467d8b9f19cd06e60dc8c6f02a231c20dcc18918e506de39a8b4e836b33640b58cda832304340d98cc4821b06d40db8191031a062464a8c97191e320c6428c7f18e6043463841b7836232920dac1af196506ce0d981b1035a329a0d9c1af196906c664e8003193d06be6558155195906b60c381911931061e0c581871911062e0c7818b18f1063e0d5818f18d506ae0d581ad2022403c62241ad8016314a0d5c18518c106460c3818d190d061e0c5818718ed062e0c7818b18d1063e0c78191201e40346214191801631420c7c18518bd06360c3818918e9061e0c5818718cd062e0c5818d201a402c620418d8016313a0c5c18518b906260c38c650312062c80490071879062e0058c4a8313061462c4187830e06248059009187d06260058c4c830f316c0c2cb4918ad002e5a28c48801300245f9800a830700245f8800a830300245f7800a82ff00245f6800a82ef00245f1800a800f00245e1800a800b00145bd800682db00145bc800682d700145bb8006800700145ba8006800300045b9800282d300045b8800282ab00045b7800282a300045b68002829b2d2c5a38b6682972d245a28b6482932d1c5a58b62828f2d145a48b60828b2cc400541439546002a0a0caa1001504fe54f800a827b2a740054137937e002a098c9bd00150456412800282271d0c00141118da2001a087c6950005043634980028213001c3448004820f001c3438004820b000c342800081db000c341800081d3000c33f800081cf002433c800a81cb199c00440e38cc60022070c6470011037e322800881bb16f400440db8952002206cc4a700110356183800481a70c1400240c386060012060c301000902fe17f8004817b0bf400240bb85f6001205cc2f9000902de17b8004816b0bd400240b385760002058c2b5000102a6159800081470644002409d831e001204dc18d000902560c58004811f06240024089830e0012041c185000901f60c1800480f70604002407982fe001203bc14d000101d60a4800080e7051c0004071827e0002036c0c3000901ae060800480d302fc0024067817a0012032c0bb0009018e05c800480c302dc002405f816a001202ec0b30009016e058800480af01dc000404180da001201ec06b000900ee033800480730194002403580c60012019c061000900ae02d8004805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x9361178d86846f34b40c7422f86960d1412682371a9e34ac1174345868a35ea1a5cd15068f33a467f405998fe0162131cc7d00b108ae131822b068e3fea115c22b2005098e131834b068e3fe21a5c22b20010bc61788fbb06963ec2178c2f11f8909861308fb906963eba130c2f11f85097612e8fb706963eb212ec2f11f81096e12d834d1ea1096e16c8f5c84a7094c1a68f4e84a70b647ad425184a20d347a5425185b23d5a11ec23d04a2076c73e4251800a3a2a11ec34f1d3108ee11d823d03b639ea11ec0051d1108ee1a78e96846308c411d81db1cf108ee0028e8684630d3c74a421f843e08c40ed8e7684630014742421f869e3a4a0e9c1d3043e0d84721421f800e394210cc26104320d847204219800e393a105c25d04160d8471f420b800e39320f2c25b03ca0d8471e41e5800e392a0dcc1b904a6043c6a9823c83730d146bf418f831e094411d82311aa1063e1a28d7c80b3087c0f2818f043206e4105805887db1a9401f8b4c829f05a40d08173029d01fe0aa808500fd0d465ae862b06a10d06000834087d7055406380a500fd0fa638e8b5485e705a417943118a520c421bfcaf716ba2bec57e829116a505fe2c8817f0a5a0dfc2df43e788222f3c20943e580ba01ac20743e3882a2e5c20743e1980a260a1efc0bd01a613ea0c9c16d0a5205bc0f7815f032505ae2fa8be10be102be057811e818b05ac06243dd8a2a2d721edc7d916a50f663ea8b5287af1f5c5a943d58fa62d4a1e8c3d116b50f4e000882a879f288c5ae4183830619a207ac0f516990f2649b8b5a857b000415e43c3926a2d6a0bbc17713850f064558b56877722a45ab43b982d2053a1d9c3d316b50ebe1ea8b5a87570f645ad43a182aa01fa077c0ef169903e607c8b4c81e303c45a640f381e62d3207bc0f7169900b60a8802c83cf079c5a8439f8a2e2d721cec51f16b90e6e28e8b5c8733146c5ae439782da064a0f1c1e316a101be001806e872b05a43a3425f84be2d4a1b3c36716b10e4e4518b5686f3060c596436f914e2d5a1b2c36f16b108ce1b28b58844320045aa411982322d3a08bc117169d00260048674836314b42988b68821f08cc0878d311a6634a4693810b0442043c698810b1a4e34a4699873f1a26345c68081b1030a339a110cb4d025a2d3c6888d171a0206c438f8ce6821f0de41108d131a22043c1108d11072a0de41c981b11a0633a410f81e5031e08640dc8059041631f45c08c7e872b08846888379169a33f468083930361043e67d8d01021e06c21c9c0cd19cd0e4618f8325028d0e3e25d8146823b04745a7438d969a032c09580f286d32d641b2836905be00f40a5437d94ba308c52a405980b23242110c2211a350d261a48fd886f70d247eb4379844234720c7c18f197907960f28ccc86ef2d4c055829d04ad0dd64528b5686e73ecc5468fb486db0584051824886d737ec3f28dfc86c73c5c4ad8f1886c338e40c88e3686bf38247058dfb1bfa37bc5e08de686bb1f445a9435b969a03c45ce80ee86b3168c5ac435185d6147a152c1790a3907a60f48b50845b05d45a8422792ae254c5b5421d8b4206642b641bb8d3a228a0dac7750efa05220c8cb5503220a945a84191903a2d3a0c5c36b16b106263bf87810291061e28c8b5c82fb169c19e412196a61d7c3ef87d4821b2444486814881ff2d3c0ee8b97024103f620e841916d1035e763838b1d91002e0c48351030e05f40d78d590316089c10e800b021a06440da8d391a4e34ec67381bb01fa339c6948d27197232ec06b8727169903f66608cd501fe339c6948d271992332c07e8731169d03fe6718cd119c233d468480ff1a3d087610e8cef045a042c6824227845a042c1138d091a42002c69d4351868a360a0c4cd951b260d440c48d8486a306bc6aa824b04aa08d61a28d80835f08d41a882211a4206bc1138d0a86a334dc1108d1b1a22344c69a8d29174a349a110c1af1a0e34140dd81b1831a33aa0d7c18d043a33c20c6c22106a20d640d781b100b206321acc18f197d0d460f28cce80b32d645a88c8f00b23232003ce45000e391a002ce7f000a3a021a7ce8d11263a3a1a6cf4705963d221a5cfa906263eaa1a4cfd50c163f4a1a3cff503063fda115cffd00123ffa113c21d19ea08ac0f2819119a508761138347031e08721a3c1e519a1063e65c818f169a024c65d43459aee2d543c18d7884af095c5a942879bf60a1c6fe41e5999202b466541e196a2078403d81e4868705ac0a5434185ca0c7c15e433f96b60cfc6158936867f24bc5ad433d85d6145219dc9cf13a2052219ccb59093201441b243378af212e427b43358a4e14a40a54333899e13340a3433191ea23fc0a6432f96b620fc4c4890f15aa0cb64988b5a8657181c25b85f884d309a40a5431b812203c218ccf8d145e3e3a18bcc0713050c56535887b14ad09161228b8d04910c4e53a8b568623057c15a430f96ba0b8c293830d8a3e2ec428c430b96b60e94160430996a22d6416885a1057e0d940f080b700f6052a156c92305590c1e43c8148860b3f6c31d8fdc860721ec4f18a56860320d430b83d085ff2ebc0f342fd93b627640a442fb90f6228a17cc36916b10bde6d88dc684db37ec1368dfc823f047c5a742f592722d6a179c74f0e8d0bc67de817f1f7d0bbe78b84211e310bb67c68f8f1462)) (q (ReplayFast.packedGroup 6 0x185628b853d1ed63acc7538ebb1dae3ba477d8f0f1e463ccc1298f671ee6165c7b78f6505b23cbc78f8f0b1dee3b9c309ced31d360ff22cbc2631f0e165c22d840704c218460c08401059a18422d4c3d5181e0d720daca730369164638f870b08d9152e2d085af10fa10865358a5e80170dcc210800b03ee365a005c1b90015145e7af84cb1ec10dce6a581651a99098e1b98b5d0a2e2d4202ccb5700b216445a686a704c51496292854b16b514f679e8f3b0b5214f45ab45a98b522d32308cff30455183e02e805b01e9182e5ae82eb0c0b16641ee45fd806215e4023c163038100be023802f005905f60be8b5c8b5716ac2cd8a588bdb11cc23d8b6889d71634275814a8bb72be44eb8ac68bab16ac2cd8a5e8b9b0b8c20d83e28b9720b442583d28b8734a40968d268b832d342948527066a09bc017846c8b7f014c5ac45bd85d6123420a45078a0e2d4a2ddc0510b6d16e658b89cd158d16de018802c808b00bc022802c8b6b166c2b6458594d61612072c4f909ee039428845b396ae29d41ba45b185920b9c15e45a993422d5a2d1c09d029514de29b83c08b3f0e040a5459d8ade2da228acf8708b614542cbcf951f2e0aec7bd8f808ae302442b842b196ba05bc29482b08b2b37ec3f68dfc8b2718440c1418f8a220c320c6cef71e163c7a085c18d0216063a2c8c263007e01622c7cea51d7500d607a803501e116365ad808d083e0b020fbcdab03ee36b22c5cf1708623c622c4c14b091e00dc0e1418796ba061c5e6839a8b0f3dbc7c045858626157a2bfc0ad06b915ee6e88dd886ab2d7476380d706aa0cd41ce457783aa10522b9c031038515c60b182428ad718242fc4565824e2d3a2abc9e30aad15866fd87f11bf9157e0b184fc8abb29cc52b455b85d20f722abc83107a515562d58b508aa70c8c18e81468aa301240f1454b9cc20b5c731454595ee18e45ae45438592051a29ecf3b08fa3cf2292ce6108f2398a288c5250a21147e3ee851e8a5b14b45ae453797ee0eea277cb530fbe13ba298c6d5029114b6174830c8a3f1f8c5b5451d9e1e3c8a040c0810741146e02984b4836b06d452b45198dd62d3a28bcfb30b563ed228ac34d04c206042008235059a0952288c52316d1143e3f0814c8a1b37646f7450b96ae1a84284ca7306ea30641b745078fc21b941eb450596ae29ac41f8111872604441e045038af20872279c58d0ad913c65ad86d909ad033e06780d1028d13be3af83da89db299452f41c383862ea40e444eb96b60b3c20d83aa89cf06740a3430186022d6a272c7770ee60522259c4b30962051a271c0310635132e26589dd16b913860ab81750771136e0ab8195077113665ad86d515ce135a179c77305e5135e5ad883f08e913164e489cb0291130e41983d289770b5460483d683f307e40ff828a812f025c5a642ff96a20bfc144438f89720e3a18dcb4d051e0c6a25ac03101a2065c01644ab85d20af2254c217042a051a253c2c9057912960f781f30515128e0b983b8893f13242638146893706fc5da81c0891f07bc0f9814a891302441e8430d861a2d7223ec47d133a2d6a243c3270652051a242cbf5169a00fc23f898901e2120e0488b5a8903274c4ea814888ff26545ab447990822d5a23bcf231e4a0bbc7858eed1ded11d65ad8989065911c65ae85250c460e72236cb4d01f22e3c07944699eda3dfa128cf631e7e0942233cf1b1e59118e7798f0c88bf3bcc783441d9d9a3b8a1fecea11d6d09667508ebc83b709640ed43fb9c02385a1fbce011c390fce1a28dea86c337546f5434f9baa37c2126c24d1b8d08be1178da2843f36246d141e5845e3672003cd891b39001600283611d9d0016002834f1d71001600281e5043e001c7344005800a3a8a0f2c3f303ca0ff471743f387e20fec70c43f187de0fdc70143ef868a0fcc6f64345868a0fc46eb4345849a0fbc6e4424d83660d146d941b3845e09346cf415582aa004c13281b2845f08dc1178d8a86970b2c4db424f815a06441274349964e2a5a1a3cb27137106360c6841c831f063468b818f069634ba11bc18d046e0d1c68c42f185e20d22203c2f1080d0d361a6840688b73e2c7cd44599f123e6a22bcf8b1f3111567c48f98889b3da47bc444b9ed23dda222cf3704b5110e78a8f2888833c4c794443f9e2a3c9a21dcf131e4d10e67758f00886f3b1476d4435847a3ab20e9ce2303a510ce71281d2885f37e4706442d9bee3832213cdf91c1d10966e78de08017002c6df4421801636f220ecd17046d063620e818d19d910766748d0284573fb411542559fd608aa125cfed1fe108d67f58ff0821f043c6d341b9821e3692005c10f001636a20d7c1b91b19043e20e823504aa092c08781af1aad10760dc8d90883306e46c7422b9fde08aa0c0cfe103010d267e88348880f3f3c1a4437b9f9a0dea200cfcb06f50bc67d382f0869b3e9417842619f42098212ecf9f04b9096e7a2825a84a73d0c12942d99e820b641a68f4c85b30b647ac43619d6a0d3e0028e9e847b39bc11e423b9cda08ea118ce6b0461076e733821e800b001c1a780051cca076c73a4005800a3a0a1a7c34f1d21074e71a81d2843338cc10c420b9c62082a12cce2d03c9001e1fe8259000e38ac1b08e3a800f001c72443fd9c2a0fee6ff83f79bd20fce6e983f19b8a0fbe6d783459b36) (ReplayFast.packedGroup 6 0x3cd412943098b5e2d4217cc2f90611119e076846686e703b41b9438f8722051c1c784a68d7312643858b4e8d5f243c35c454592121aba244cb5b0c2e1222222c44516a9097e57d8b5315ee151412f46338c662d522ddc0c90b7518e60d08638896312c42d8455790f6155a180c831060113860ca84e0854b2d7431682a482ab00340aa45b7809e16da339c9210ce514ae2a0852a897312e41d182c90681087e1f8821e8b5316a45a946bb9122223c0a446b9963a05ca35bc83f16ad1ad679982528d63242435846b38ea20e52358c1ad0d5f2b643cf8358830b12f425f8146819b03340c28b4c823b2d3c08e8b85023d106620c844a8d5721f45ab45b78192065c2db46a986322d7208dcb4f023a2e1c08d424780b6017c12346a59e3e01a63208f2f05b1019e033806d048d018e0318069048d1a863d687ab02910de6570837888cf0cec41b83d287130e245ac425188ce094234fcb4f0932015408f469d92260e945ad430790fe0c1a2fac5ef17be17d234dc7230e420bf234ccb2316a91a5e3bf89db14a905c65ae852902e2061a07ac0f5169904d6288813502760cd2124c0c30295090e121806504911a565a98de506d637bc7024647969a33f4323469393122d5a0e5c03703e6072a348cc0113051a3e0d6888f07a509a613382688d0f18342fc44e387ba02ec1cd40d1969a11ac5a680d109c51a06316820d02d5167648b891b029106c6094812b036209ba2cac5750b390d7e705835f1bca37ba253c2e50746129a2b0c5950ac2053233bc5df08d9198605383a08bbf031c06481468a5714ac29f8b5d029628c433b457788f23dca116c2eb07c501c60388b5680f7202c53c837880e3178c2e2807100f6120c347407b8cae2d5439081690e46052443c871d169e178c2e885df0b8a01c4330865b062e01ec0ad8b550bbe1794343407b85960f4c5ac807b0aee08b45ae44839312120c340468f96aa1c445a6468d96ba166c1cd468b8e461c840a4468996b60b3c1d54687833a0ee43918721050608b45ae46858122024c23a4683822e2e7408c468188fe26241d743cf8e462d520ffc1ff0a210d6657d8ac685730d642cc8b5d15ee0f3a03dc68100f6215415c468183aa0f8a330c72302d21c840a48711169a0b5c1d5867c8c1710445e5840e87572d6c1d58b8f076515de42a857686ef20641ae42d180aa0b4217ccb5916a201342d082f900820afa04bc04b015d024e049809682e71e9456c8ac680e71ebc57c8ac680e301cc5ad890f02d22d5459185c50ba217942f187110e4a1c743918721169a2d3c0a486610c160a0c1bb8b590d0205ec038824500fa05cc447867d07a621540ea849916a2102c02a80ad06ce0abc06181910cfd1a062f285df02b60ee40d08b508cff09bc07f467d90622d5a1bbcb4f121e2d543d28ad9158e2be45a9817306ee2d420b9c17316a119ee025811e8c17177c2e88b5d0c1605d45a8460b8c162d6233cc17507b919de001814c8ceb21541e9466196a216845ac40738af2198432586510b8a177c2f280728ce7274c0db407b90aa01ea337c5cb0299079e5a881e7170a07a2159c157052f0a3c121420782b613da0dbc879098501ee42b83dc80e72d5433b807100e61ebc5a9814f16a101ce038807316aa1c445a682970ce601ec5aa871d169e1c445a68725083619bc159826f032203fc0db407b96fa0a340e280fd00f6081c145467396aa1c445a682970e3a2d3c392841b0ce619bc159828b04de064433a866c8cef19dc0d08b508cef056c1dc4675805603fa339c07300e219ca14bc07300e22d5414b8807101a19ce0e081c700f60a2a14bc297048519c643c83d28cdf059c5a8466d8e221c942b280f88cc7202439285650cc519ae14e81bc8cd32d640c58365170e199e38e8b4e8ccb271c57b8ac68acb1c4438e85651699198e5a6880d006e03ca330c2d301222d3232fc165038919760ee805d022d196e39182ac819b033438f8b4e8adf2d3c09280a1023913ce2b784f28cb31264055840a811f090c04782468cab04a40958b688c9f03540a5464980d2018c1204647821608dc2e18d108a7b18341e8443d88fe0b2c21e89828a2f2d440b781ef03cd14560b6814c888b301c11043738902130a131c2630a2906be1b98d9916a236140fb81af1b4236d220cc53d0889094628b853d04a10976131825c85b314f416c43f186e610620edc52503b508c6292823080b30dcc02c83f11c3908ee292823a886b149421a41b986e606e2322c373035d08be02c8373045d043e1b9810e87e70dcc02c83f287df0dcc02c83ee800b01641b98525000a3b8a0f2c05906e60792321c05906e60fc470b41b386e601640d9423786e6016411b410b86e60164085434586e601641a28df0884b002c212434d84c60d32178c26305e1101e131840684c3098c130444d8a2e1132225c5170895094e29e825284b714f479c825a8c83145c7b244798a2e3d9a16bc47905ae2d6a31fc14b066a0b3c27c41c1838200e40e3425f96ba05e412f463d84da382207bcb4f093204740ee80a700a2051a07ac0f716fa03d231cc59b02ea06f2319c7af056518c63d78b5285832d6c23582c08c5334a439f8d26831b2d6c77782ef0319093602c83731b320932311c28f01e10cb60488093065918865a680f3171a03da2b8c6170ae1186675d8e9b1d49))) (q (q (ReplayFast.packedGroup 6 0x260a166c26105991c16382828a8eef1e143bb400599fa00123c8c1c716fa07120d7c1af0e65190632087328e6f3b4c39b478594d61dfc3c086790f091e3e0c882208f1709bc08e437b96a236640fb80048083010420a42cd85e209740c0837b04960b34115478989321da2330c83b12c60bd2237c4ff175213e20c1c5830c0211bc14c8182896b12fc0c285530969150617e837c8a7f2c64039434b82da035a101c203169d0d0e043866085db3e347c782ed0a8214fc1a14347868e0d2a341c683169d1d163a28b4e842b065410a4755853a045a341c0ab053a1a0a18ccf850b2e116c7b78f6b06321d52359c2d91f0913ee3ce86b289eb13ec5f384f48f0f187c2f8452b946614aa3b7cd8516a236640fb876e8e4f1c9c1368e048f0b0cec3b3470d8c561c3209cc13902691e0e01b81c88efb387c10c40418df20104124477b9b6a1cca3bbca59186629523b4c3bf0ed11dd6768873684070a741014771969e162413787468edf001c17b476d8422084c0a344538596114c18b474f842217843a7476b807e0e4a3b4c0a708151d9e52d8c0d14bd1d9653589c50842303452d474b8e963e3a3b1c2f71bb51bbe3778a5886c30bdc1b0444b9d8e3b2422588f916d5162e78f842b9e2e3c642c5842a8ebf0dec166442b92ce10aa3aeced10e6e3bda309c6130e6d1c9e6ed87268eaf15dc7e487568eb7082c6ed8e1b0e4f379434a8def0e4d1a9678586a48eb3386c105464f882a1be432747579f0a1d567ca875384c218423a7c2130bba051c15ec2e505791d3630f80df082910864e284208e9714fc2a0814a8e93061421746159df23c2c10086151e3d1ace3b086b28e8f028408e44a38536077210ac215094517ee2fd81468e8b02ac34142078c12081a20ec3fd08391d0e41886748e831a0c5a7473f82b60ee2353c6a7133620fc1c946ed92121bb2309ceb31d4e3aec309473b9bf60a046fe471982ae0ee2386c3b70589176e48a85da8c2b0bbc77645fb84d60d02234cb5d1ef63e04234440188020b32142c5fb0c022da2131c28504c5165e142859687530a141d48614849b1c64386824c883b0ea420e40598e1a1c6402c4439875210e216dc3a905b508be386822e87e71c3438c83f287df1c3438c83ee83cb1c340f246438e1a1c64321410b8e1a042a17bc71905ed0d1638c870d0689109638c842480171c640058dcf1bc506061428180859b0a14166473787523b9a39ac7191b991cce38c8dca8e630ea4774472f8bee2efc2f7450f8fbe143a396c15907711cae0b1860909ed001638c83a90e1a3acc0024611850a101c308472984da3792393ce071ba20d82015c02b06e11c9656a809116b515562aa859b035509f613e8b6887ef0fdc105471f8626295a24bca6b139a295a182c0d50146052a168c49700110a16168828516ba3f6c5808fdc85a30c145a942859fb618dc7ee41fb85a22d620fcc1f903f603f213bc7e504ee2d4a140c2850502052a38dc19b16a1128e0ac84a28e3337041078dc28c7b2d4c6f38df30c79083e5aa87b1041e2d4a38ac4ff175a13ea2b5c62f0ad51c4e2bb8f8489cf0a2c1d9419f833e139a1fdc3fb03b51c3e25b86090abd06ce3868b4f1a26170c0d94647829216741e9414f82b6053a11bc70d046e191a386c0cd19cd1c2e4c4810d07c11c1e2538ebe8ce3245c338455f8af2157a33cc87b110205222b5c4b70cae0edc2b54629896e10ba11bc237021618a468942f596b6262417a451596ba127c1758678872b1dfc1ca442b8856258c28a43bb807e0eea382cb4d024e1bea01ec03d0df51c0e20f80a107cd1c061058e051c350e8e1d181468d9f056427b420b8d9e082a0edc6cf03b50866367821888671b3c21941d38d9e074a002c6cf0009145628a814a8dff2d74175835101060f72301c60303051bf613585f08df72d3401b846c86b324641ac46f9882a018420546f784260efc053807e8deb3c8c23b857b86c63c0a1afce0906be0dac2bd46f3876e17da378cb4f00aa03fa377c31313d2132c27b44699f223e4c18c8f6b08d11b367c68f8f14661b3206bcec71d92035c2cf46ed95aa1992374c7b70d151b9e402881116d51b8e4c48b568c0b2d7430285990dc3020c1ce4177844e05da36fc09509fd18163028b5c8dbb2c74039409f813e046a0c5cb5906ca2e1c0c543319d8e0cc476446db96b2169c02a82328db31d841ca46d786261aac52b46d38e420622368cb5d0b4e0a42367ce290526389a087c10f1b3236821d4cedf1dba0ea44898b5a8d9b3e342958f8e86130c245ac44858c362b541d7438187022d621b7cb5706de12141e0429196ba18b414846cb92ea0882364c19f0b7505562ef81548d8f02b40ea894f0932102a362c7150e320522361cb5900aa124c11941f183ea07c45b446c180c6019c12380c48d7f297c6058a548d7b2d740be85a705d62f941cf46419b0a087c6da8db703ee365c00343c396b6263c1e1452595f21e7c56b85b888f320c408683d2889b01a4100cf1f1e420d8c781845e83f707ec100828a885f18242fa4427885e109c6fd8dfd1be6379c5e08de488973b1c76488fd16ad096e12d844c8463096c225420b841608c20dcc1b91b71043e0878dba889b11e422642d988f23dd211ec2d91e363cc211dc23b0a4a08f475745af84763aaa253c23b1d510b6616c864084a7) (ReplayFast.packedGroup 6 0x47414d812b024e09bc0b084f709f2037c2ca41fb8b421c745a78055013a08cc15781bb096e1fa4279856d0aea07ec43e89890c121d1415e81eb080a2d4c5ae85f9058a1db4487802d0f8e0fb42d941fb969e182425b87410546033408e81270caa037c27c816104de02de05b81fa813b1c7424c8b4e8107027404181ec81bf14ec07080df0a7209bc2b5814a8fd31c745a784b7055e068c0d0875289bb137407082448fab0a4c3c7460f8c1e04723c7cb4f00aa1e3c0ee40b7816e08ca0ddc1bb139e274434541bb94da1c743888b4d16ae06ea23cc1d504650bce0c887e8837720fc4c481bb169e01542d084990e8a1fcc3ea8b5305d611e45ae82f30d1500b6064802c876b017c3f8431d876a0c72398c90f0e611fd615180088fe7015424c82328fe3066424781ec8f3b1b240a3469391261a4c18b46c18eda1e72134c2a30945053e5a78055053a053c3a080a50721082613486c10295053e104814e8ad7022c06240bd969e126402a80bd04de15ac34f857f832215fa017c02f029506ee5ab887f03751fbe04a82408fdb1e3c08b407580ea0e4214fc29d053d0abe38880cd096e0abc3f687c50ace10ba3f6cb4d16ae21f42d08b570e3a2d3c37b82d700aa12644c4823301521f2453982eb16ba07541c983ed005a051c0b4869b0fb51f260d187c88fd7020c04e81e68a6f14dc5ab47e982f606f23f3c80708891f8e0c884ee8fbf262443e831689c30844270438983ee1dea1c2cb4f00aa0e241c284a28dff2d7431586fe8fb71c8c390868b021a1aec1e94745969e015414e87448fb3205c110468d82de1a321eac3d507b2304c5a947d7811603e20dbc7230e4206da360c08b0d811f560ea82328fa7189c5b4413b827601ba3e8c20d0c5e17c2168c62705a11f16108821307211bf61068609029e18bc37e42af896e1de4157478d850619d22b7cb4f03c21e622b5cb4f017a1e62157c2af16ad0dc60b08245014613f2157c56b0e3a2d3c4878b1d13120dc44498983059615bc0c8829d055d15be2b58989163a243c1b8889313060b2c38e8711169a2d3c02a80cd03ba168437b8391034207842b7473f834208440ba873e855f1c445a68b4f0b421bdc1c881a1042214543888b4d019a2d3c02a87cd0e7e05ec0b382af04de02b434f451596ba18ac28a456f8f9a09ba1b8c71d169e015424c856f0e3a2d3c24c8b1d0fa21ebc1b8819104422624390872300aa243c16b85a1050608cc0ea84790d1621f453987c70db21e34456456f96ba07aa1b8c711169a033438e8b4f00aa168424c86f70ade1bc405e826f0b4207840d087c4817b02d405e83708fa31c445a6871d169e01545a9829d0e89027e5a78125013d1f3e5a786f7028e01c2373c6e716b91f3605a80bd06cd1b9e0b78529030d099e13386e68f9702d405e818a8f8b1f141194745969e12643a247c98342051a2b5c56b16ad1b9e0b082448ad715ac5a98b1d10fa29cc4c48321121e0b5c38e8b4f092601541e086e716ba07aa3e3c87d163a1c745a786e794e61de44eb807314c22b4456581fb02822a2447c8b6b0dce205c31947c58152051c0d182f88f871e944038c030441086670282188a8306242a047c18326052a3d0c4cb14a91e1e08582371a261e8467e45ff8bfe1e1a1bbcb5315fe0dda3dfc243029512ee25d8b5283672d3467e81b28f73006c00c801d0b111ede257862b0be11ed60ed83f306d60fea377c83f0e551ade3778a5488cb1adc1c9431d863a0af21c6c4650719011e14780468ac31584001873a84572c3440582208303060411547b390fa2c7c52c47b18142047a3d5c2830db9136e57b86af13c2277c34541d183a2136a3d4cf1f04a507460ab81d1038d162e2c582528ddb16bc75f434b86960cc2301cb1d0dd9131614c860285ab2ff416a41b7898a06dc0a4473195aa1cc2393cb4f018e1c9a1a3c3470d59095656a86dc846b08d412a47a7851a11b234ac6950eb11d7e5f485ee84530a3c114835a85e3042c003425d9ee23e047cb826105e20604115875f04ba0aec7c846ed8dda1ba443c885506e51a0674d86808ea71bdc2fd444d88c61132398c9c70db91c9e053811e869f37446ec834f0e4d1a3e7888f22815702ac08e468184b21cdc75983fc879312bc304868083b737441f783fb0e52076a143c98905ea2fec1e4427d9bf637f4143827c8b732bec2dc445b85b23e1415d8f9508b61d4a28ac013001e14520aac013002a055223cc879020a11e2219c0e901da1a3a11dc4330475074e0e9823a886b10cc21a424b83a610d20c0c181049508d60c0823488731cc421c47358e623bf2399c7311df506e60dc8734821f043c39a42199c42086231dcdb70e6518de31b8b5d160218ec5a946c58d8a2d52330c66116b51e8e38e8b548ad708342b5446781d2119a1b9c0e906e516d625681990af216d23d0c70916a9085625f8214830719340c144fb939613ea37bc0c70ded18e631c8b508aaf24542ab42f38f56272c3b082f28c2b18540c6430580da0c123cfc037024e07cc024806e8dd714e429d826e89472d3c32a84a316d1025e5a78127012d0dde3b0837687d702141f5437796a61bac1bb479d8c1217ba3ccc26f03b9190e0cb8195028d076e32181da8e971d2c7c6420b9c0a0fda02cc059041517d630385f48f2f0614395479585ee0d3a3c9c98910fa)) (q (ReplayFast.packedGroup 6 0x88433881130d1503de3918721035902f65aa8b5701ee1c745588ab7155a0b0c03f82d716aa1e9403585d117d62d3c1b98b5b08ea1b5405e8723050502f63a28b4f0b422d740be85150dfe0bac0bd85df0f120e4405e40f785962d5438e80718b420b0c03585e30ba22d54325865117d62d3c3a28b5301ee0b0c3a28b53169e168403585e30bca2d545f586ff00e22be43578b5b05a60cb207bc37316b6243c56c86dd16ba05f428a835105d608b40bd85df0362102c327866101ee02b4001850f03220ada1b9c06b0bc6179419f807107220cb2169c33f07210b0e5aa871116990ab63888b5480ff01fc1568b55058601fc23f85e30b8a1b8c04883d085871c445a642ad96b61b8a150c2ad0a4901fe5a8807f121e0fa45a78b5900e20a841698b4c85432d6c03585e30bca0cb419283ca8103064405b856e80ff2d543888b4d0e3a2d3c5ac80810d9201ac03f814700e1085e2bc86ce80ff2d5438e8b4f0e222d3406685e30bca029c03f408196aa195c38e8b4f0e222d340668b590bc617142f28beb0d32224c2a4831708a62d5c10b808116aa2d64192871d169e01ac161408181021c8439187a502d21a2c367837312921202040c39102aa0e840408b5b01262b6426d84d716ba0a842b2867a89032b5c2408ac6842f2d641928b550e3a2d3c03582c316b22d544498453064a1c745a78711169a1c84391806b0bc6174420583cb05d62d6c5ae8ad90f5601c45a9821707210b0e05382c288d32d3c09287b08863021c07a43cb8bca0cfc161436d969a03240188b690caa1e9a150c57905410d0e5ae81ef03e6123c171854c867f029c0aa432d8bbe16dc1a18146858701c40a3406b97d601ac00b8011002a17ec5ac42b995ae0ae2035c06b05922d6a15cc9190cc907ae38880cd0c462d32035c06b016202a416b890f0002178c2e88b5517d62d5c15c871d0d162d3c1f183cb017e0b0c56c828708622d641a0849916a607ac4f086dc858701ac2f180a9057217445aa8beb0bca171405880010dd21c743888b4d0d1603345a783e3051e019c05f8b59068212645a981eb0e622be43b0870f16a20db42d080bc83d72d645ae86050b3207ac0a580330cd10ae65aa8b5700d602c4054871d16b22d3c234865716aa01ac05880a905ae17142f28beb05920b0c266890f0fbe243c30185790e3a2d3c5ac89890596136c14b870f06e2024c045832d067e052c556893d12b2012c29582b9046513363888b4c88d32d7424c86db16a101ae2f1806b16b110460b18336859b3dec7b88f8108d23e5c16643418c5e1962163cb57107e2d5c53582c685ef11ec17b42ab8d320aac0e6cc3714ad06de0db88f1039901ae266834080bb01ac02e841087130fc45a88d991b420e222cfcdd90c7a37d41af405b80b601841d9406580da01941d94593883e028409280c48aeb15e40b1848f03321e422b6c1750e5915ae24683e785d61be208ccb4f01420f9c03581188a9b193c18644b39f2a0fae13084b2842f085c1f545318ea214c2280cb4f024a1d1a27ccb4f014a1d52272c085052d1376167848e89b312b419a855e8967101c30884010d3208d222dcb5906ce2f5c154442f8d3a243c31585f687f32d6c48884d887ef02b439e811687df2d3c02a878f015e18c21bcc28b07550d3e14785fc86672d74259830c85ef160c2c9412f969e0cd42888049053604bc0ee41db99fa2d345a78d130b86076a168cf7d08b62d72153c98b06f1016611b83f11b421dec00382f7069e37441f780590e520fda0a7c67908ce0522017c02f029e0c845ab82a7163e224c4c4833307c21d145a988070d2603343cd82d1106214dc3bc874516a61e6c5a78055059616843c781990fda049408081e10ade07ec16f836686670a9c199802f121a2c7c0a788070f360b42199cb530e3a1d12168c71d055e1c745a780550e420334272868b0fda05a41fc42af89322d3a0dbc51f11e607320a7c14f005e1c445a6871d169e0c9437b8332829f00bc190871d169e01543888b4d0e461c840668b5713120c7c1928893055e16840db890f0d260b2c2178283029e2d4c39886090eda1d4c3e7816902b6081c345867d09f215d41e9853709ba07541b3838505460b4205dc0bb06cd10be017871d169e1c445a68325055e15321fcc0a7072106de01783210e3a2d3c02a8711169a1c8c0668b5713120c7c1928893055e16843b683f90d260b2c2b58609085e1d4c2a486510c9605a40ad82070d1606dc33e8501048a075429b80e1070a0d9a2b5c02f055e0c9438e8b4f0e222d342a644e3824a09bc0fd82e106cd020e5ae8b4f00aa16840bc80af012e0a74152862d09c604943a08083029515362d085150ea514e631685f087f304340b4875287db2d3c5ae865d03ba049c137838b866a099e170839c810702943e4808282c3058429484f88413099c104429782c60a5a15ecb4f03ba02dc13741fb8716167a0ddc989060e0f82017c02f0e222d3208dcb4f04de052c04c811a81bf1b7c27b409d82c213dc27c853b0b2900be06f85a1013a00bc38e8b4f00aa0fe411940df813a1c745a7860900aa06ec25b82af0b421d0415180cd01be02da04ec71d09322d3a017cb57019a168438e8b4f00aa027405b81fb0ca21fa430481bb096e0abc06f82bd0e2a13dc1038095014200bc3a942bd8a9a07ea06fcb4f0e82) (ReplayFast.packedGroup 6 0x9bc33b437996b60e941bc433d8c560cf22f9cc07044111e67778b5b08c611e2218cb4d019e10c20e2cb570f2217cc0e243fd8e6e3acc1fe466990fa2d5a2fccb5100aa169c2fc466586121b0a330cb5d05ce1b4232ec6090f6d19660cc8023003e006c2cd80828c9f1c445aa4647950a2994530455b874a156a30bc5790c2d190621b8e9b094d0a7e2bb829e83bf2d6424681de8c7b2d6424985468c632d64172863087c7104c1f180ad0c6e0d72318c31f046518be2cf877c85f729ac41982fa8be71a9c5a645f18be62fac2f846238062099230bc4b7083d176e56a85da8c23193c1ce460390aa191a0c5c18b1e2d1386165843d0d2203d2264c4c909c110de21b8eb31d7d178e3018d13021619043b785e28c0b01542d082328c07180c67e82370c821dbc2f146038e122d52003c237000d17f6326865316d117ee02a84930e81048e09280a1024517e65a881790cd51056011801d06f22d6a05fc0b5017e10522f2ce110ef9178e1068e110eb513462688f8c81fb2d6c07e83aa8ba3244c1db83e08b9b0b7c5ac45c58042008c00e8607038114565ae85a70a2916e66f98e088b6700cc32745a39126133202ccd9916a2361402c459990fa10822adc62b0d0d07b602681f303d9151e5ac82e70db514e626585470e3d14ce43e8a6b039913ee3bf84fa8317062c78c405983ee0162275c3a509d514be539853884f7181c13d413596a207cc09a431d85920c72168c6b500d2096c16841b1836214bc299865489d72d6c30384ea855b2d6c04682ac892f21f424b44b38ab62d7214fcf8508ae12ca027cb510346013c14f45938e3a2d522b8c02100fd056e0ad80170eda1824121456d861e052a2aec3bb07820c4c24d454d874a0a2c20b427b8c5609ea2a4c9d9074114e643e8779163e0732295c9d9111e297a292c79b0fcd146e32986f28a1f1bac32a4503920a1e4a273c08f09cd13f631583a50b9913b6235807e81ef2d74256859b05622d3c18780f704de138e02480fe86530ca42db44db8722087219bc2c9066d13365ac849905d61b6a232cb5713121192262c607095e14e20b8cb5d0c5a12bc0b8447985de3c7a23ac2b716a1114e3af85f2838312bc0a58335038110ce0bd817906b9107e16b86ee80ff2d34137807f0295104614785708817187c3e943f782be07bc3c8432b80d60caa0dcc1b91b56043c3228d85177236b2102cb4d007e08121f6c4e316b10fa6076878c845308a45a64255921e09521eec9190b710a7e14f8b5082fb27240be43d18f862d521e5c71116a90ed6264873e859b11ec262422b84562d5212ec25d05990e86483874287170c2454a437f811a164a17bc29905ed0b565a982d507b50dce0c883f686e30b2c23c436d8646146a1b2c3250d910a1e4908432838f2a1427640ab81562d3a09cc48f0f2102ce1438b5a80ef13f409c81c6805302cc014807680670d94019823286b30804129432f96b20aa45c4836485c3185c164841085a70b5c23742c3896e140a0e0c2cf08dd04e60e085a2826b01341444133826a04e40998334857305d40a3408796b611ac04383d084cf099c5ae42b7851e058c0238bb5037d07360e68a58855f0bcc0f1cbb503c50ab620f83ae852f29ac5ab426785c21b4212fc7790ab9095e1778f22849f1b841ee418b92ba257c5b5417d906619d20aac26f0362099a081cb5d0716052a07bcb5d02960cd434640938f9a052a038c147059213da035c0710b8a17945aa80f700e2024c3878beb0af21cac060806b0b8a1794081871116a9040e5a683710116052c042819f16aa040c0b18579051e072c5a841038e222d3207bc2970e222d32061cb510296123c03e81e68127024c5ab40b98f960eac06180b90315024e03885c50bca2d543888b4d012617940388b550e222d34147857081270cbc0498296817b1bdc089408396a2123c0a5816f03cd01c60388b5880ff023407a407196a20b0c038890f16b60dcc5aa871d169d01c603882c316aa1e9434c80f701062b645a78b5b06e501c603f8b5515622d5c38e82af00e1020e38e8b5480ff020c2d082c300fe2d543d2806b0b8a17442f286570c9619445f5869912320ab405e8b5d02061a645f586570ca2192c2f285c500d601fc1618083055a02f45ae819902aa1c745aa41558ada2d3c19f811282072d6c56c80f715f60dfc5a980b502f2040c57d8b530b42015414e8257076a097a081c71d169d03de56389e313ca1a2a05ec91905ae2d5438e8b4f017a05a45ab891910fa1c8c390878d0d1502f62ef8b5710fa0c5c23f898916b60b3c05e8103022502f62ef805515ee24642d089d7017a02b407b888f0ce902f62ef811d02562d543d282b90af22bdc4eb826f0d5e057c5ad84fd02aa14d429d80bc8207021c0aa810301e902f61b6814681071684161807f05ae2d5403585e5059602f448c89ab169e01543e6808315ee05f405e808300fe0b5c0b489d712322d545ab887d0cea1a2a0bec5df13ae1abc5ad8b5710fa19d407b80ad02aa044e1c8879c81ef2d3c5aa80f703220a742d48b530ec21a2a07bc1990add020e03f80bd0b420b2c4d58b4f00aa1f340cc82c300d617442f28beb0d322d7404180f716a9020e041856d0bbd020e5a780550b420b5c5aa87a501062d4c1ac8afb0dce0fb4137819116ae0474056824f0b520f5c1ee87bd03aa)))) (q (q (q (ReplayFast.packedGroup 6 0x129c76043379c0e1d620dcc1b91bb9043e0878ddc849b043c6ef400b821e002a11bc24d1bb5087e11b821e865b08dc1f8410b8216087a0d4c01503510cae00a8430861714945aa4009893a0022180c5790dad0bfe19e8b5c85f717ec5a7427b874a09ea03dcae300f50be61e88b54855f0bec5ab42ad8cb22d420adc00f02b5081e43d854882fb21e448b817c83ab132c12f41d39c2236640dc8b531bca07543c381d30712081a14ac42705290a863be81d2852b18bc0e9428794e60a1a103c2070ef90a1e58b887d14ad0a0e08583f084ab05e435e421796a637941b585b8840f377c6f9835e83eb06e46e8800b1bba109a0eacde516a6002c216842706d637446ee4077818201da0d4c49f0955069e0d481a701f10746165811c83772d440c8817b055d06d619b811282a71c8434586bb0ce904563028b5881d7085c08940e78122183406fc2110565036e33c825e81a7224c12f8b56816f2d3c02a84f8801b0054006876d09c901ce54481b6804b009438e8b4e808b059c14540258e2201cc5ac8499008a2c644eb84cf169a2d4402a802516b61c84391868b04aa05a437b8b5703122d6443e852f0a82295c1848313056e00c40a3879705ca02c411940098546189c3298008804b2d640228b5100e6126458c89d7099e1ebc28780cd0e3a1c8434582030a0206240b48761072a024c0b280b702ca2c644eb82550d5e181c37b84110bd219a40128a56816f02dc1d28607013a052c37b8b5710fa06d452b8313004a0fdc0cb8184817b05640ca86cf09ba1e42038c60707ee065c0c28070804b0c4c27b8b57059e0b24539814b028e0fdc01282b6816f2c6424b8b5680e72c644eb84cf0f5e04145a880b70bb62d6c1d280730e22196c36e8b4d01be1c9423d84a5090901ce5a8807303ea1c4406f40739632133c3d780b70bb62d6c1d280730e362d4405e8a470ffa0c245ac805501d2143c0668711169a034c07382d7052a036c14340df819a2d445ac84990a1e01cc3fe84cf0f5e015405e871b06120bfc0f3817b06ba1ce4056811d163202dc2ed8b5b074a03a408289d7169a034c28081270cb61b741508725051e2d5c27386730bb21b1a069c4cf020a275c30d865b0a7d02de039871b16a202f41848b5900aa133c06980b70b06160406f80eb01be01cc05b8b570b02160c28784cf01a61c6c5a880bd147a291c3fe830916b20154076810509322c644eb87af019a24542ab83a11062075406d83670bce0edc237898903761c443f583c1169a14040fd40eb96b60e9407387111699039e5ad83ab01fa129414440df80e602dc5d485810b06143c26780d30e362d4405e8a470ffa0c245ac805501d2041424c8b1913ae1ebc06682d70f9a0a5438e87110cb60a1c1018b4d141a036c2808093074a17ac0618b5b02e6091206dc30916b2015424c81d5141a0d9c1a083e306ba036c05687390d8e045c14d840a81a7275c30d86070a7e24545ad40b780e61de438d8b510e2202da039cb5116b200040768105008a2c644eb84cf16ae19e4181831504be0c4c06982d7022a20c4039861b16b60e94066871d0e222d3420a83ab01ce0fdc06f80eb07ee037c2f4833f005103ae0ca85e90659039e5a6849904de1c1414983ee81a7011458c89d716ae03b4082867904be0c54181831316a202f41848b5900aa000424c84cf0f5e143c06680e706ce1c74388828704062d345068501012603ac3e680d302c613d2075c14b07ee06540cb86f7028d039e0ea828681bb028c12240bd81da041435d80ed008a2c644eb8a550d7e1d9c189871b16ae1e1438880b796b2015400084991632275c267850f169a02dc48a817300e6186c37b8047051e058c018876d030a1e5c0a3824300ee07443e640b796b22d345ad83a50c0e0fdc066871d169a1264280828f16b62d342c487050d11027604e8b5a808b01143888b4c813b106c34440938e3a03342b28049023a15fc07f4045808a1a2c0b485f916b22d4402a85a10c6202f2022c5f90aa22d6c06680910dee1834390872305061c445ab83a50002248443c82ad019a15445ab8b5b0e3a1c8439182830bf22d6443c892100021bdc30683a508fe11ac239831716a214043e480550b420114066850f099e15440358b5b0e3a1c8439185f916b22d442d0805500021bdc3e4850108f611cc49080910c1a2c741d287af0ba6176430f86270946039c04e856501d6139c240859509e60e440a98093040d02765ac85a100aa080c34f86f1015a10140c8835d08b605ec06e81e6808b0cac2f4876d0f8a0be402280b706e20a6c151814b09860f4c16b809c855b0c2c18082ad08360f4c0ea8b5116b21f2402a85a108b608cc1c887c502a6052c137803b0c41139e5ad84e7011e024a2fcc49916b1157629b855c81fb0a6c15180fc8aa315445ac802f16a115465a88199099e03345ac849900aa168438e87310e421c44391890f0f5618c43878b4d0c3602f425b857907ee0a3c36780c10ee102be05780768403118c10044cf96a22d4c38e8711169a133a287c50f0e222d32101cb4f00aa080a287c71d15f22d4c5ac874516a102be06084f680872d3c0a5826f008602ba267c74516b10fa629a850e87a31de458c83d083c72d442d381790bf20a7402a81e287732d4414e855082a7054c0b384cf07710a56082829507d119ae5a68021003e) (ReplayFast.packedGroup 6 0x3c0c23b82311dee3c2c14787b90e96115410083eb083a3e5408381ab1f0903d65a68b4f00aa1264065846903060db41db846b0c0e0c7437b80910eda12d40a380f50e9217fc05e865302e500261db84990b4e18ac20285bd002a00241f784150325046628b83ec808b36143228d1302163844150824d042e1df43208eb303ee06cc3b186950dda3a6c75280a500822d3c5a685c319fa2d6424c8b531bca00f47e48f9d1e063cac6cc87b50c260484787844108ee1ad412d81191ed615dc0d68f6f00d2185420e8389020e10ac17683a9053e3bb47bd83a5008904665ab898910fa2d4c3cd85330b322714535883f09f60a9c3fe87db00e6283450483da80832d3c5ae84cd11262d6424c80550b4e0bac1b3803d169a2d5c24b8f2b0c5614547be8eb31b0a1914689810b049a085c708877d03ee06cc3b186950dda170c67e82a10c8237945a98fc91f3a3c0c35e82bb02de01040cb81d704d6366408c87b503f60a7c1158f6a80832d745ac803d0c561af40b782bb0b4e045c5a7849900aa0bac1b384971e5613345a685151efa3acc6c286451a26042c12682171c221df40fb81b30ec61a5437685c319fa0a843208b531bca3f247ce8f0304a2224c5ab8b4f093229ac26f84e9037a07141ab8041077a177a128cf6b053e36643da422b94d606f20f2c64d0c0212720b9c5810ca90116257870302e500d63b68b4d076e032c37b8185028e2d6c0ca8b4d01220a3c38c83af006a01120d6c5970d32098a0b9c1630c0e19740b9863e8357162c2bb41938c86079a0b9c21b032500f601e8b590e3a0334101413d969e032c1f341318eea063201ec3d30e3a00f45ac8b53100e0dcc0988b4f00aa12643a080a116ba169c066823f066a045a098c64f169900f638880250f4600f45a78496822f2d742578350807b045c3d18b5d05763acc6c2864519fa087c12682171c221df474d870716b20bac02a85a709320d9c5a685c3054219047958f7d03ee2d4c6f28b191f3a3c0c68981e50d2a3a940528ebb0262126402a8b5d05d6169c5a6890f019a12bc315803d08d211c4158839d061e15b42918771047e0e0c14c826882632d6c77782ef072a10ec7878f230d6a096c22a84af0c561bfc1d286f901ae1dd40c6806905b23e1412e825108be10746cc87b4822f1e8c5a7406f90061f6201ecb4d0d062d4c5ae862b095e2d3c234803d032208fc08b8335014e122201ecbb503362d742d187a515b218ac257830f169a2c64110822b0e461c841498803035a05cc2aa8a5703562bac57a82b1027a09d4137814b16d6260c01b866300de00f4098827107850426011802101ad041e083810906350e2600c801b01ad0dce0c8863285132d74257843708a509665ad8b5d095e1bfc27542399d4a3a6a0dec28916ad048674d868104b20e22080c4dd06e6048203acb4f09321684318820f0a021e3c3f6805702021f240de8075047113be43e8779163e1c842584453969e1de406682b104de03fc0c885f280f7264403d444b96a63b2422581b708a5125e5ac8b5d080a125a273c3a50516182a229caef03750ae602b82b8854f2c7c4058a69054d03c6078827308a513965a9879b0dca1f8417941e58ec636640f244e3963227342a240738ece01cc1e043fd87fa3bda26ecb5315fe13ba190c51f05a90b0e19086570585133e06a846e87ab1f8437283d489871dd41c444b194d60cec52b44ab8dce040a1eecad707b9125631284950fe9129e1b981ba894b1bb41ca44a39d4a031a1c0c7630f2904d65358b590eca0c2409a81e1029617341c08366853f3acc7538613014a3aec1c48f0f08861bd414f425596ba18d412a431d897a0c7224bcb59092e2d7224ec62b095e17da24bc4cd0a2a154a244c52d0c85031e1a080c688ff11fc2358982890b132c38d856314a9067e0a3819f069d08263048208872b18641ca426d84da1c0214fc4190d6a0a7a240c6250c3a2da2100c46304023c941298231053d11ee5a681250fad116e1b18f031e150326048853c80872d3c0648042887315e41fb443796ba12bc18744318efe295a214c5a716a10cf6752833c884b190c0e14413851e058c2bc81cb8332072a206c40d17be104a211c14903121b621f3cb4f09221e2a1ecc4870b690f5e2118b5a874f3a9c12c439f8af21caa100c20108f10e665ae839f17d20e621d1c3a70745028e05187ee834b06945a841bb87ae06ec1ec435786ae11a40fd43318c560f9a18dc33116ad035e06b8b58814b02941b842dd96a203343d78b530e3a080c5ac40c7872a02967598eba80772d3c052805504de031c16e402b807600aa179c3d705e60f5200bcb4d08d60c6a00acb59002e00542a9863c847f2d3c09384e284730c240f08368843f087c31d8d99000d03c611c823f01e104ee247813b0295108e235848887030e041e0431985b20c6220dcb590722133220ac48f084610a40f8440b84ca12c2202c62b05d61e221f8c77d0c810fbe0ba85130ed2051a0fec05503f90a2641f8989078107a65a881e9051205bc024828a87c737941b043d3804a2d521e8cdef0431095612a8b5c8757243c3c943a18eda18a2085c10b0c7636641784295884a0a52150c00b049a109c10b82a082ab05545ae422f850608ba1caced70e650e2676b873486e33b5c21c435f8b5e10da1a0c5af1d810cfe2538436867b)) (q (ReplayFast.packedGroup 6 0x11740038893006a2d5c53580f116ae20fc4c4876a81e3111c004803516a62d3c0038b5906da032c27180f116b904e65a781250c1d04d65ae81b10b4e05540b7818682331f5407940f1899208a407840c985b610fa01ac7110e3a00d44e889cf0d1500d60038b5d169e00540838b5906da2d6c02a84930b4e2c7c5ab8a6b10fa295c0cd8517019200d4235848f04de0464195814681932d6c1d6846b0f9a0322091cb5d098e198208cc19502ea079a084c2730d81041e00382c316b103d65a9879b064102de5a9844b0dca0c6a03dc03f06e9001e0038b590e3a1d12020c5a11306033416580b7072203d2003c13b16b22c7c5ab800900aa041c43e813916ba01ec0048b57020e1c4443e8a6b16b2015458f8b5d0b4e001c41f89890a061c843b582cb019a1c8c258819b0211001e777800916ae041c3888cfd065a07dc6cc8da10ef6093410b8b530f360f747e485c316b2379458f8e1103a61df432082db0232361400387630d2a1c7468987b51d360a3c77786131dee3e7475984a51e22110c795825705a211e45ae85a70e2221f4091847d019a1c8c39084b1083a06240cd82af026a010203dc5a707f201ec38d8723096104ee38e8b4e827314cc0be86d2826b00fc23d41239dde3acc3098ef71e22095c22182d108f210741c4825882330f3c277410796a600245ab810702fa13ec345410796b216840cc8055163e2d5c03d8b5908262d74156851509320e94315841b05d60a2c083407b90fa29ac5a9879b00f600245ad83f915ce20fc482850309ae0bd44d189a9127a24fc4a0872308ce0bcc19d81890a62147c530813f13ed0426147836f023211b2083c0a7082d03de018847a81eb0b2c15e402d80aa068c192802c8083042402040a58e4616740a9408196a637941b583d080eb2d740f18b4e809f2d3c5ac804f083501ae24c80550245013e05381fc80131c7400480a50e8a2d62004c04f01020be403a862b014a03d40408b4f16b601ac0048075020e09ec0278b53100e03341b980f704360dfa083c025009d01ae004804f00d503d60408009005e2d62040c04f16321c7403a808116b62d3c27e8009020e0664260859b014a156c147822504360dfc24787830105020600480f500ea12b40528b570102013c1d580cd0c560b2c280830f0ae904c60a582e30c2103d63d1800900ea029404081070b6a12b431583b701e9041e004804f00d50206012804e80eb013c5ae8024809f1c745a78081001201d402784c10df9020604083a5020e00245ad802f16b102060048075010218ac26082c4810302041d28009020e2d6c0178b58810301d45a981070012164c5a7879b100e02040838009005e2d62040cb5b16b2192c328862b0b36101411684b903f21f240f481910ef2111203ac71d00ea02943a28b5880eb1c745ac8b1f014a041c040813116b6002425b85f516ae2d744038b4f00aa1de4539887d00e904c60838009005e2d62040cb59169e12640048b53020e02942b4808080eb033434d807514c102065a78b5900aa16843bc8567019a020418540f5861e2d3c0cc84390af2032c227813d0a02029c1a180f480f72c4403d41218afa0b32083c7a316b2002408384b7014a15e45a78365043a0c7c1d04107969e041c24c8b58820f033405280090ace15642808199087215e45a78b59022a0b9402a82df06d2123c393879102b2044a07ac79102b2121a052c7111699024e0fe8b4e80132d6404980a5001209545a940a587962d32004c00916b21e6c5ae862b0b4e201c3d18b4f00aa0a22049c0090a5e2d5a039cb1f0a6500260398b5900121c743a2407380e61c245a6407380122d64066820280d30e0c09d4045939e0c52004c71d001100f626a84d3027100d6010801f00322d3406584ec80132c7c0048b5b05de3c0c7778e9b1b0a1914689810b049a085c708877d03ee1c440d987630d2a128c7878f231d663a9475d82a10c820b6c21d803d074a2d645a784991f923e740228711169a002401e8b5b074a181c04e82ef1e063bbc74d8d850c8a344c085824d042e38443be81f703661d8c34a84a31e1e3c8c5a78b5710fa170c67e8eb30e0e0a8432082db08762d6424c8b530f3637947e48f9d1b321ed4309818d04a6096c03989c50eca14cc2a5819b006a3cac03483191ef60cc40418a111416024a039c2ef1f923c0c1d480f51e5501165ae849705d618ac26684af06623cac1aa813105a101061c48082806b2d6c3038b4f169a0c741b6846b006900261e58b4d16b22d3c02a8499008a032c234803d03060db41db8d850c8a344c0858e110542093410b877d0c823acc0fb81b30ec61a543768e9b1d4a02945ab80410b8633f45a98de51f923e74781887d131236643da861302423c3c220800903ee3614689810b03661d8c34a8de516a62d3c5a685c319fa36643da86131e063acc322824d042e1df43768e9b1d4a0484787847705421904052844116ae262443e8b5900aa126406584690f3600f47e48f9d0a6627145738a6b107e13ec2a582a70a0a1e040cd81bd0ed601cc09a810d032212ec056869f024e10ac08c8f7b020e37945a98cfd0f6a10741a5801709e1041e30a825304b60c6411e845f002e3bb2004cf6b00123dec07a8eed020e066c0ca86090dee07342a984b5028e0c4c2c282e5056e107c36182a90e9a0eec2d68384820f) (ReplayFast.packedGroup 6 0x29bc11c8681094a062c77b843f0d1e106435a871308b206b40c081a904c23e547c786cd13f20f52027c00b16b6181c01683ad009e00f4043818506da2d62027cb5b0012010c1d6846b16a61e6c0168d850c8a344c085824d042e2d3c2e1800b000e12bc7bd84bd0c0e2c7c7ce84cb03ee3bbc7b5819b0c860f2c0378e110202021c0aa8cfd16b23acc15086950efa2d5c74d82cf09a209bc09d805506be3a94251887d004a0df40b6868105b60734323830915123bdc537818b016e1a3c21f841d0462118c22a87a90ead002e38e800a809b052c02680688017002c3a28b5880171c740218025005a2d645a78007001615e41b2804f16b6181c010806b017a0992027c007005a2d6400582c316b62d5c0cc85a10af221f4004871100862d4c57f8b4f00aa139409084390c0e1e6c13787230e42033434d80570032013c02d8b57033215e443e8b1f0e2200640278473011a128427089170b3a064c0b48165036a0ad43c884f7013207c41e380e10189016e08f805b01320ec41e280ea80af010c0048b5315fe1e6c016814b091e000c01b865f0326245c2e580ff0fc60532005c00716b6181c0168b4f16ae010c004887d00161c8402b8061003a0b3c1bc406196b60e945a78009000e00b40218b5b0c0e2d645ab887d00161c8402b826f00aa018424c805a80c32d3c0048007005a010c5ad860716b22d5c43e800b0e42015c1378b53163e1a6c066872300aa2bfc3cd814b0b12000c149849903ba03c43c781910efe1b4c283806080b71a6c0668b5315fe077408f8191015a016c2d482d70ec20292030c59d0cdd015e58f83f7062607343c082fd00e9002e0168d850c8a344c085824d042e37945a9836b00162d3c2e18b5b000e2d645ab800900ae1c4467e813d010208ec795887d163e3e74303879b008607dc7778f6b0336065c0ca81cd00de384409d8265062629bc53286951d4e01ac1af80c705b6033434d861314aa3bdc544818b087e1a3c20c86b500c209bc03f8019011a013c0d384f705ae0b241e380a50c861d8408d80990322031413b82d480ff052c01b82b680c33dac00d801f06221d2c0fc40578e22001c0168b5b0c0e0eb40358043169e00245a9879b16b2124c02a80cb01e201842358b5710fa2c7c57f8093000e00b45ad8607075a01ac0c18b4f019611ac5ac8b5710fa2c7c021819b032a0734189805703220a8c110866300fe057c03882b507d20552049c97d0e461c8434d8075029609bc001803703ba04640c886d30a0e19ba03acb1f07ee0c4c52f8431061205243f582d280af0eb45a780cb0926181c02a82fb03ba04a4095826f02be01c415a80570a7614d42fe85ee80d72d6c167807480871c745ae84af0085013e00f857080872d64388804f169e2d6c5ac8b5d0b4e010a027cb4f0f3e0e1c1c1805516ba2d6c24c82eb019a2d3c0938b5d0df607741468299054612040c7404396ba045c31586ff09320bac2a680a1066900e65ae85a7169e045c24c8501066900b602182f916ae010c0128b590e8a00b40218b5316b2201c1b98b4f019a01aa016c04316a6201c1b9804301262d745ad8b59169e0154027809f096e18e415f80a7007200b41d140a7820e175a04fc1a303420e8a027c04316a6201c1b98b5d01262d3c5ac8b5b096e027c02a86390bbe013a049c043163a1de453982870606279434540438e3a2d5c5ac874501260b2c02180cd0a01010e5ad83a516a6024c3cd8807008606443bc86ca8087001c5a78b5900aa010c2d08093163e029c16584b716b6181c5a780cd01aa00742b740a785962d4c3cd8b4f16b201540218b5b100e068c0d081a5019a1fb4053838e81272d4c004879b16b6201c0498b1f03fa064409f83cf0ee61c84183859d08fe0e942c641fd81262d645a780cd00d5024e5ad83a516a61e6c403809303221de409f40938126033407f409380862d3c5ac80550b422d6c30381ff16b6181c0218b59169e015400481fd008603340d081a316b22d6c1c78057012507f60fe85f083ff078404e814a81ab2d6c0f0814b059e1a2405c80d50a9e13fa0fecb4f093210243a040e38352060204fc31f0b61010e38e80430a5e2d5a021cb5b074a2d5c5ae84af169e2c7c3bc8b5b0c0e29cc43e87110b562d640fe8179098a05c414e872f04ce0a9409184a9019a027c19a85c100860ee407184a1091607fa0fecb4f16ba1de45398b1f10fa2d6402a85ab100e2d4c3cd81fc806b07dc01a41fd96ba18ac14441f99ef6079c3ab41e988b2079c15d8f7a83c73dbc0f141e78aee115a0f1c5771f0d074e7888f24838b3c3c22041bd9e1e3c92005c00b085906c60058426835b3f241a641ab9f92101a0d4cfc9080104c60988b5c8293180c0a4419385fa108a0c6c35306ad034e1c880d280df1e6c03741738ca612520acc3bd03510556009832a82a704f41a241218c96048209fc5f316a904f610f823681ff2d3c093804901fd04ee7088b531bca36643da41098b6a0c9c2648108820304043b1410796ba169c25541019b320bc2078cb5315fe040201ec2cf007901d6267868880c32d3c0658b5b024a023408e8061058100d6117877a800f041c003803516ae0024039817d0e2e062201ac0350e8a2d6201ac00700122d4c27d8b5702fa1a2a003c71116b2001c38e8074800f1c740038b5d169e1332003c71d000e))) (q (q (ReplayFast.packedGroup 6 0x19fa05bc063076a00341ec40b38c1212dc0ad819d014b007414780a48007000c00e4095812a2d3a04dc46306b10256093867a81131e842c2408596b2126408a407d807e119203cc07d00f20902031c0030039011e044804680670cbc019824880732d745ac86bd02ea05bc2d3848d05d600e42a985b280732d745ac82eb00720cca030cb5b05920f5a023c09b048100ae095847301f500a62bc8046802300445ac402785c2067a006c6090019004657c8b5d0022169c5a840118c6e2be45ae82eb003a000c0308011004e2abc5558ab1156600ac01484af16b900a65ab801d010a007401b828f005100ae57c80630c6e00ac0814085851e02443428b5b083e0c0402bc71b0f722d42014c66d16a9009e00e828f16ba093c0ae80950b8e17a4122849f0052026c01381c880572be42578b5c80232d5400884990e3a2d3a008caf916ba0bac02b802b003a01841478aab15662d440f98b570166021434282d700221092059cb55003a0a3c336405796a2015c5aa409584260074042824f0b8e023a02bc63715f22bec03180570e3a2d3a02bc515003a2d7437b85b7093e09ac02b406195f200745ae82eb155e2ac45aa8061169e1bdc24c809516a2145402a80d3046502be5aa813f052619b204acaf916ba169c5a84067812a0372031caf916ba2bec1758aaf1566007431b800301160a3c05783bd0bd60efc2e480670566018c0a38031019a03e2057c08b05d61be42b583e5019a1aac27040678b92019c12386b9081902ae2528eb280df08d434c81808007000c5a8402d80ea3a6a00dcf031dda3cac252858f00de00b420c801a805b3c0c7768b5b0a3a06f4016842a814f0cd416940a58af2058c057855e813f3c0c17786a4813b1a3c22d81d281270e0413683e3066d001e35a825b000d006e22a86b50e2601fc04381a9046a2c840c040078036001a03ac3a707f9001e7b5800680d701ac2bd8074800f078c0f4807f030206a4043800705763dec2c3408d89861d74049804d01190266177806a81270bbc064408d88321ad4046401b8d66116403f81810352006c043408d8e26079c046808701c5001e7cb8006811b3e540d540879f2a001a040cea7068101fe7ce81ac80eb0dc40e2406f85b60712035c371087d01a634d80a480c31c745aa405b8b4a05ca008c01102b100d601a8b5080af1bfc09840538e222d52027c9d108610136177868e8087081c0c481cc80830cd40a587cd08dd00f65ab86a30a1100ee175862b0a4100e65ac85a700a60c8c0ef402d9e160e243ae401d969a1c445aa401b85761aa2001c00316a9002e5a784910a0100260b785290a41001e7ce826080071c7400d80030012001c0058b59033200bc21c821516ae2d3c02a829d163e24144c4887d0081002e00d82c316b1001e00d80070012002c25b8b1f169e000c5a9879b003a00b40cc857907ee2d642d0805516ae21f410385030d161b4c16589a31352033434d87610db2191c0b2803904de1e3c40587f701e900e63e683df017613d2016c02f16b1007600d82c316b1002e5a7801b003a15e40cc83f716ba0024257800b0b360a94293826f05220334016400b803a001c00d8579000600244828b5d095e2c7c5a9803916ae262443e85030e220b2c4d480cd0c120e7c209828f02c60adc26c81390c2e15743b583cd02862904537800b016500e6001800916a61c8400d8b5d095e2c7c5a783290cae1c8c3588108805b100c055401d8036000c0178b5880371c74066801b0a022d3c24c8b588037006c3a28b5880370024001801b169e2d6402a801d16ae2d4c57f87210f362c7c43e82070a06062416589a31352033434d868b039a2954323876114de0c2428f84a701e9007600d8b5916ae25dc43e8b1f000600245a98721040e06240e68a6514de2bfc3cd87230d1615040c9876106122a2401c8191003a00b201cc00313122d3c24980cb00aa2d4c3cd800905f60774056812d03761f740db81770a3d00763dd82d480372d3c5ae84af00360a740bc862d16b2169c091817104ce040c01d864303d9006e001800916ba12bc5a78b1f16a61e6c5ab8b5900aa169c00d85030596033400e812703ba04740c880ad129610cc17f401d819a00e45ac401b96ba2d642d3800300122d4c390879b095e2d3c58f8183019600541b6849302e600f414d87230d62010c00d801d006e1e7c0938387009a04741428511090205ac15c818680872d3c5ac80cb007100f65ae8b4f0b4e05cc249805503062d4c17d81dd015a049c094812b026a18dc30e8481037607c42c087e502fe1f02016c1910441002e03782268007002c25b871d0016000c5a78b59097a12fc2ef805508d22d3c24c8b588007000c3a28b5880072d6c1d28b5b0c0e0274021800916a600b45a78b5b00162d645ab84cb009e00f4391887d00aa2bfc3cd8607163e015c3bf87fd0da6167426e85070b960534001814b07ee0c4c2c08a5f0612160c07e81e080af1c84391804f005a010c005800916b22d5c43e8b4f00aa2d4c57f84bd097e177c58f84cb06020df41fb805706121392027ceef005a36143228d130216093410b8b4f0b86013c00480070086002c2578b570e2233f409e8081036208ec2658d9903ee054c5a9836b1bca0fcc105835f05b62c7c43e81c71e562bfc7bd8f9d1ed6066c012848500de073409d8a891d66) (ReplayFast.packedGroup 6 0xdb406280150e122d3a005cd8519fa087c03184af003a2d5c304800b008a009400f836300323df401180e11bca02d47088b5505763dac0fb8dd110fa262438e8b4f1a2606cc02d809306c2008406585c300c63a6c6e88d850c8a043c0d8824b19fa087c2cf877d067e021c14781630936005c1c685811dda09f425183fb019201d404e823100de1c4c1bd809a8043007401b80a70ed5002e031801d051e058c304808b0482017c036802309922d5431583b701e2002c067845105d2105a005c01d0e3a002a00fc01d00c6008c00c862b001a0edc01c40198046018c00e800d099212bc019802300c618245aa801d051e058c0138019003e008404582430482083c1408040804f0094011801d16ae081c0708b53016a12bc3048b55008a009c5ac836d018a00545a783770d8900ce31583b700862d642d385530b7a0bac24680090065010e2b58b58808303845a98b5906da025406284bb002a1462013c2070d421eb44408042804b008c00880b480472d5400e806316ae0a3c0b18609095e13240068b1f10fa008c045864904860904036805f004a1a740138905085e173c3d1840f0e222d3c17480cd01ee051a012c28f0e22013423e8989090603bc3118b5a804700740318b5709920034304887d16aa2c7c257828f008a0094008898900960f8418b8b4f0596008c00e806316ae0034304887d16aa12bc01280111312012c18b82cb163e0f845a78711008a0a3c0b1869b008203345a78609003a2d5c257804510fa2d5458f828f018e1ee401b80570aca01243cf85810b0616ac07981dd01b20a8c14d81d7090204bc1cd4041866a11bc16b876b008e072432180b10a8d008e52b85d50e36015c36980830002008c0a385bf0081009e5ad8027002101361f08317019a0742025c01d00c62d5c30484af004a0044022800d10fa2d5458f828f121a24442178189055618ac2d58097015a16243d1864305d2033405b404783de0074147869b011a02f2022c01d062616140638334804b0664052401196aa2d6c00e828f002200dc048866c80232d545ac801d16b6000c00880250c1a0de401dc0e7001a150a008c025002200ea015c01d06260ada008c01d00622c7c5ad80030c1a0a3c0488dd116ae21f477780cd0e221c740f580f919fa2d3c6898e9b024a09bc19685c300a200d406b810f0b3e06c421a802b0ef22d446cc80591b0a38440fb81db0efa020403a83a7067e128c0268099002213f40e08917106610f4034401180c23cac5ad8b571dde2d747bd80070e96027c008817d1ed500ae38e8b4f003a02441478711019a03e41378125163e183443e8045005500ee00e803102a2009458f8b5b0c1a0a3c0488b5710fa1b4c06687110e3a1c8407c8b4f09620494137802b8382058c16786b716ba30dc297830108e900960128b57003a2d6c015803100060074147860d0122011c0ae80a3163e21f40258089061200ec0df83130a7207341a8402b96b62d5c0158003003a0244306828f011e084c0ae80790146039c0a386d3163e183443e8089061201740e6807316a20c4c2978071003901765ae82e7073100ee001860d003a024414780a3163e21f4023815d0096022418480790a5e097c5ae84cb007500ae00e800301221834147808f02ba028c0238b1f01ce21f4000876d0062012c02287a3169e0bdc2ef802b00ba00741478079008e0574051839704fe09e418985810a7207345b480d10c4a2d7202ec1bf03aa0ad2025c71b0ef20722012cb1f16b6000c306801d051e02445ab887d0e46012c000805d008e023c0ae81010eda1c6c3bc802480bb1c8c025800116b6183400e828f00ba2d6c001801d0b9e104202ec1090bba17843b6803100ba00740188001020a2c7c5ad80030c1a0a3c04880e716ae21f4388871d0b3a2d3c2ef805106b619ac07c843d029601a416b8833099e0eca02ec4e706f2040c05f814b014201742c88b4e8213000c00e841116b501a600e80010006039c2ef80ed020a2c7c147887d00d22d742e28a6b0eee0dbc18483ec820712643334101811e17742e780d08097033458f8b5b0006183400e828f0122039c5ab887d0e221c743698721169e12c4006841102c617742e785e104820344080804b0765040614782c9059e051c07b814a81a3028c03c8585039a061a030cb5b075a007403180e7001a01840a3864f01a102260448a588177083410440b7803a02ec5a740b5803a195c05b408d816a0072008c0110119015e3bc8056818b018c0624027804e007207fc3b70022079207ac6270022146a043c183003901fe2cf829507e101be22a807f010e03d403740fd9b32018c0fa40fb9b32018c6e881b881eb00440d4401b8022006a003c011000d01fe008807e81e3004424e40eb80221972071c0110fa1038600883c881bb00443a440d580221c32069c01102d502f65ae862a816b0c3423780a9016a190c2c440ad851e2d74294816103de0c3405480c50c8615ca04bcb5d0c5610da04ac19110322d3c24980cb00aa1e62025c30508dd009601881c8802300945ae8b59085202f45aa802516ba12bc06682dd16b2034c5ae8b4f09320074093804b012e02540ee8b53015a0644008835d02f610a417f40d3969e126400e8117066a14045a840c7806e0ada062c00d0992051a012c02516a902f638e8b54817712cc12781d703b2)) (q (ReplayFast.packedGroup 5 0x2d6c5ac802f16a100165ac8b55000200140178b50800b2d54001801d0e3a00445a786f7012218245ac84b90009001e147801c800b037c089400180122d745ab8b590022001443d883113b203b40828b5100c6007414780010026003c108819502ae18240c280dd0e5a056c34c816701b6001c2c48a5f05be0c24005876b0782070c0fd81cf02060d9a005c989002100065a8800500020074031800b06da00340a3400b802200140748105021a14bc4c48b1f003a2d44147820710f620c400080ed00161c443c98b4f019a1bdc0a38031005614ac088836f07262a2409b8347040900163908004800f0c4c535858500ee1e5a002c0fb16a2018c6e88189163e21f40e68a73035e167c07e801d14d63a6c21a802b0062058c14781f700323dec00b8d85062636640088609001a1e5c0c2803b0b0a3bb406080150e7602ec2f185e51bca38441af833d015600140c48b1f10fa07345398b5100c6007453580170c12058c0158031062600343cb81850b0a030414780150eda02a405887a3169e1a2c3328696800b3cac3d18b4f1a26170c178836107f60e9c016806b013a001c38880050899005e00e831314e6031a00ac0670f7d002e00886bb0e1500265a8801d00122d6430484af00a60052004c00916aa1de45ab8a730f6614bc008898910fa193c304801d095e18ac06a80f501fe034c3d1845d08c211245a78b59061212bc1a882eb0266188401f839305ae0ce43a7400996a22d64304801d095e2d5400487790e220052004cb5516b2002402a871d169d00260088b57131221f45ac8609003a12bc58f800b16b2040c2d382eb00120d9a005cb5301c617443a240098f462d3c00d872316ae1c8458f887d096218ac2578b5710fa00444c487a3003a2d6417585a70012002c53980cd031a01ec257862b0f462d6475982eb0b4e002400e818d002d006e5ac810305d6169c1194017800637446898283021e00745ac87451bca00445ab81030a02170c25782eb0c56169c004898910fa3a6c30482bb0a6e00f4297850b05ae20fc418883b19fa3df4187830d08e2041c7b586a10ac200d41378523047e0e0c2dc850d0c4238440c882a3053608642f6807f0e0202bc072801b04462d3c257862b01d60c3c1ff83f50f150056264800b00c600345ab8297002e0664014834f033e0e4400a840b16b5005e5aa80170d322d5c0058011107e058c14b85a7051e21f4027807d0936137c1a889c50842283c3ed401796ae002c008883f052e035458f887d131210bc1e08111009e119418b87210e461ddc0a78205141e05040a286ad06920e2a00ac87d00f9002e5aa8b1f00462d54005801d16b2) (q (ReplayFast.packedGroup 2 0x182412080e7001a066425b8b590b42136c1c885e10f462d3c05c85bb018600ec0324001803a00145a8800716ae26245aa8001033200a401f82c6800f2d445aa8001005e2d62002cb510012000c00e8005001a12dc00380b3073e067c05480b100162d3c042400b8e3a2d52004c00116a900165aa8001000a) (ReplayFast.packedGroup 0 0x74001816300022d6c20880110af22d4414781cb0122))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80008004000000040000800000000080020008010000420200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80008004000000040000800000000080020008010000420200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80008004000000040000800000000080020008010000420200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 58, 76, 87, 101, 115, 155, 174, 206, 219, 235] 0x80008004000000040000800000000080020008010000420200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j6.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j4.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
