import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x115623444)) (leaf 0x1622bc5382f)) (.fork (leaf 0xe615429813) (leaf 0x1fa3b4758cd))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x106a0b) (leaf 0x1a233c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1468dc)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ce1dc33863) (leaf 0x2023f47d8bd))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16e27c4b893) (leaf 0xe45c124e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x133e604be)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xc217c2d81f) (leaf 0x3e87b0f41e638869072))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15623c45883) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x150870)) (leaf 0x1d236464889)) (.fork (leaf 0xde1ac2782f) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1de39c718c7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0xff5f73ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x124e42274)) (leaf 0x1e22c456831)) (.fork (leaf 0xf617c2d84b) (leaf 0x2023c4778b1))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ae35469893)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xb8d6a236)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x14b866)) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x102145) (leaf 0x1e639c718c3)) (.fork (leaf 0x13e25c4781f) (leaf 0xf15db256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x141e7c284)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1c61cc35863) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x16224446889) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x15787e)) (leaf 0x1ba3446684d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1f63b4758e3)) (.fork (leaf 0x15e2b45582b) (leaf 0x10ae0e41a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 28 7 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 2 (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 37 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 33 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 41 5 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x138840)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1e23bc758af))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1ec3983b) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x157ea8290)) (leaf 0x118a2f)) (.fork (leaf 0xe21a432849) (leaf 0x6704e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023846c8a1)) (.fork (leaf 0x17627c4d893) (leaf 0xe9dcc252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x13a66d280)) (leaf 0x1722dc5a899)) (.fork (leaf 0xd619c32863) (leaf 0x1fa3d4728d5))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x13e2444788b) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1538f6)) (leaf 0x1b633c6588b)) (.fork (leaf 0x1e61d439853) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1318b2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x12c651278)) (leaf 0x1e62dc59893)) (.fork (leaf 0xfa1742d855) (leaf 0x1f63dc798b3))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x12622c41803) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x14d86a)) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfa1b43284d) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x14227c48821) (leaf 0xf95eb25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x148689288)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ca1b432825) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1aa2644a893) (leaf 0x12689c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de37c688cf)) (.fork (leaf 0xfa1d432835) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1da2c45682d) (leaf 0x110619430)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 47 7 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 39 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 35 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 5 (by decide)),(pinD h 52 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(inc h 43 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x118e2a26c)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1aa1d42a853) (leaf 0x1fa3b4728cd))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1a233c66891)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1ee3cc6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x15369f28e)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe21a433865) (leaf 0x5))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1be36c6789f)) (.fork (leaf 0x1b22644b889) (leaf 0xe6dc638a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x13766727e)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x10915f) (leaf 0x1ea3cc728b5))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ae34c63897)) (.fork (leaf 0x19a2b44688b) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x176ee65ca)) (leaf 0x1d6334658c3)) (.fork (leaf 0x1021c436851) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1025fd3f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x128649276)) (leaf 0x1762d459833)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1f63d4798e3))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x2022043e879) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x14c868)) (leaf 0x1ca354648c5)) (.fork (leaf 0xda1ac3282d) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ca38c52865)) (.fork (leaf 0x3785009f1342584701e) (leaf 0xf55e3258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x144e82286)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1ca19431825) (leaf 0x2023e47a8d9))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f63746d85b)) (.fork (leaf 0x16625449883) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x2b9)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xea1cc32835) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1762bc5588b) (leaf 0x10de14266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 29 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(inc h 46 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 38 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 56 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 34 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 42 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(start h 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1398c2)) (leaf 0x1622bc48831)) (.fork (leaf 0x1b21e42c855) (leaf 0x1fe3bc758af))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1a233448851)) (.fork (leaf 0xf61ac2d83b) (leaf 0xb4d62234)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x14a8e4)) (leaf 0x19631461883)) (.fork (leaf 0x1d61b435863) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1d6394718c3)) (.fork (leaf 0x1b62ec4d893) (leaf 0xeddd4254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1418d2)) (leaf 0x1722dc4c839)) (.fork (leaf 0xe619431823) (leaf 0x1f23dc738d7))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1b235c6a859)) (.fork (leaf 0x19e2bc4788b) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1558fa)) (leaf 0x1a23346588d)) (.fork (leaf 0x1e61cc31833) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1d239c54869)) (.fork (leaf 0x1722c454889) (leaf 0x108e0a264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x13065927a)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xc21742681d) (leaf 0x1e638c69873))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x19224444809) (leaf 0x11f80e)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x16bed029c)) (leaf 0x1a232463889)) (.fork (leaf 0xe21bc35867) (leaf 0xea1941a825))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0xfc5f13e0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x14be9028a)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1f63cc758bb))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x111195) (leaf 0x12781e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be33c6588f)) (.fork (leaf 0xfe1dc39867) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xe214426811) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x11361f26a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 36 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 53 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 44 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x11762726c)) (leaf 0x17e2bc5382f)) (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1da3ac5686d))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021e43a869) (leaf 0x1f63ac6d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x150e9a28c)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xee19c23827) (leaf 0x2023fc7d8bf))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae27c4b817) (leaf 0xe5dc4250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x134e624c2)) (leaf 0x16e2cc53897)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1fa3d4798e5))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1962ac45883) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x173ee02a0)) (leaf 0x1d633c668cb)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1de39c638a7)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x130830)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x126645274)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1b616c2981b) (leaf 0x2023c4748b1))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1b635469893)) (.fork (leaf 0x1021fc2f83f) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x161ebc296)) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21b43584d) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1d2394718a5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12c8a8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x142e7e284)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xea19431845) (leaf 0x1ee35c5b877))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23646a899)) (.fork (leaf 0x1a22c448889) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x18ff1862e)) (leaf 0x1da3346284d)) (.fork (leaf 0xfa1d439865) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1d62ec568ab) (leaf 0x10ce12266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 29 4 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(inc h 45 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(prev h 37 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 55 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 33 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 50 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 41 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(prev h 63 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x11ee36270)) (leaf 0x1622bc54831)) (.fork (leaf 0x1b21842c855) (leaf 0x1de3ac738cf))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c234466891)) (.fork (leaf 0xf61cc3585b) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x15a6ad292)) (leaf 0x2023045c8b1)) (.fork (leaf 0x1d21a432849) (leaf 0x79072))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e639c728e3)) (.fork (leaf 0x13e26c4581b) (leaf 0x12a824))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x13b66f4dc)) (leaf 0x1822e45b899)) (.fork (leaf 0xe61ac32863) (leaf 0x1ea3545a875))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19e2bc4888f) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1548f8)) (leaf 0x1d636c6588b)) (.fork (leaf 0x1e61ec39863) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1d22a453889) (leaf 0x106605262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x13d84a)) (leaf 0x10d1b3)) (.fork (leaf 0x1ba1742d84d) (leaf 0x1f63cc718b3))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x18624c41803) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1696cb29a)) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16629451883) (leaf 0xfb5ef25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x14968b514)) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1ca19422825) (leaf 0x1fe3ec758db))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1aa2d44c895) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1de33c658c7)) (.fork (leaf 0x1ea1d432835) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0xe214426849) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x11161b434)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 31 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 48 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [79, 69, 13] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(prev h 39 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(pinD h 36 0 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 52 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(prev h 43 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x11ae2e26e)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1da3945686d))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1ea3cc728e3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1488e0)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d21a433865) (leaf 0x4e01c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1722844c889) (leaf 0xe7dc838e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x13866927e)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1021842f851) (leaf 0x1ea3cc5a875))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee35c63897)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1528f4)) (leaf 0x1d63346584b)) (.fork (leaf 0x1e61dc3a873) (leaf 0xda19426845))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1035ff3fc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x12a64d276)) (leaf 0x1762dc59893)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ea3cc71873))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1e635c69893)) (.fork (leaf 0x2022043c841) (leaf 0xbfd782ee)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1656c3298)) (leaf 0x1ca35462845)) (.fork (leaf 0x1da1b43584d) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x109147) (leaf 0x1d239452865)) (.fork (leaf 0x1c22844f899) (leaf 0xf75e725a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x146685286)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x1ca1a432845) (leaf 0x1fa3ec798eb))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1a626c49883) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x63e)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf21d432855) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1d62ec558a3) (leaf 0x134838)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 30 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(inc h 38 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 34 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(inc h 51 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 42 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(finish h)⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x122e3e272)) (leaf 0x1822c456891)) (.fork (leaf 0x1b61742d84b) (leaf 0x1de39c678af))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1181d1)) (.fork (leaf 0x102a03) (leaf 0xb6d66234)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x15e6b5294)) (leaf 0x1c631c61883)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1be2844f88f) (leaf 0x12b826))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x13f677282)) (leaf 0x1722d454839)) (.fork (leaf 0xe619c31843) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1b235c64859)) (.fork (leaf 0x14224447889) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x15687c)) (leaf 0x19a32c4684d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1f23a472869)) (.fork (leaf 0x15e2b4558a3) (leaf 0x109e0c416)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x13e8cc)) (leaf 0x17a2d452895)) (.fork (leaf 0xfa1742a81d) (leaf 0x3e87a0f31c434859072))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x11e23445883) (leaf 0xc758723e)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x14f8ee)) (leaf 0x1b232462889)) (.fork (leaf 0xfe1bc35867) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3a473867)) (.fork (leaf 0x16a2b4528a3) (leaf 0xfe5f525e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x14ce92522)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xee1a433827) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ae2644b893) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de37c6784f)) (.fork (leaf 0xfe1dc33837) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17e2c4578ab) (leaf 0x114621440)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 32 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(bitC h 39 1 5 (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 49 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 40 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 20 0 3 (by decide)),(pinD h 61 0 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 44 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1368bc)) (leaf 0x1622bc4782f)) (.fork (leaf 0xe616c29813) (leaf 0x1da3ac668ad))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021e43b875) (leaf 0x1da3ac668cb)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x14fe9828c)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1ce19c31827) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x128820))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1346614c0)) (leaf 0x1722dc4b837)) (.fork (leaf 0xbe16c2781f) (leaf 0x1f23d4798d5))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15626c45883) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x172ede2a0)) (leaf 0x19e334658c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0xffdf83ee)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x125643484)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1b616c2984b) (leaf 0x2023c4768b1))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021fc3b83f) (leaf 0xb9d6c236)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1616bb296)) (leaf 0x1aa334628c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x19222424809))) (.fork (.fork (leaf 0x105145) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1be27c4781f) (leaf 0xf25dd256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x14267d284)) (leaf 0x17a2ec5989b)) (.fork (leaf 0xda19431825) (leaf 0x1ee39c6b877))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x16228448889) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x18bf102ae)) (leaf 0x1da3446684d)) (.fork (leaf 0xf21d439855) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1338b6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 29 1 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(inc h 45 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 37 6 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 55 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(prev h 33 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 50 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 41 6 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(inc h 62 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x11de34270)) (leaf 0x1822c4578a9)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1e23bc678af))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1ec3583b) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1498e2)) (leaf 0x2023045f8a1)) (.fork (leaf 0x1d21c434865) (leaf 0x6b056))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x17627c4d88b) (leaf 0xeadce252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x13ae6e4da)) (leaf 0x1722dc5a839)) (.fork (leaf 0xce19431843) (leaf 0x1fa3d46a8b5))) (.fork (.fork (leaf 0x104139) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x15e27c4888f) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x17e6f52a6)) (leaf 0x1d633c6584b)) (.fork (leaf 0xee1cc31853) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1d239c728a9)) (.fork (leaf 0x1622a453889) (leaf 0x105e04262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x12d653278)) (leaf 0x1e62ec59893)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ee3cc71873))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ba35469855)) (.fork (leaf 0x18622c41803) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x168eca29a)) (leaf 0x1ae33c638c3)) (.fork (leaf 0xda1942682d) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1c22844f821) (leaf 0x12e8ac))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x148e8a512)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1ca1d432845) (leaf 0x1fe3ec798db))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x16a25449815) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1be3446784f)) (.fork (leaf 0xea1942a835) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17a2b44682d) (leaf 0x110e1a432)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 31 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(filled h 42 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(prev h 39 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 58 7 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 35 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 52 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(prev h 43 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1378be)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x1aa1742a845) (leaf 0x1da394668ad))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1d239c728e3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1546a128e)) (leaf 0x17e2dc5789f)) (.fork (leaf 0xd219c32849) (leaf 0x7))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1722644a889) (leaf 0xe75c738c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x137e6827e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x10c15f) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1be35c63897)) (.fork (leaf 0x19a2b44888d) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1776e75cc)) (leaf 0x1b63346588b)) (.fork (leaf 0xee1d439863) (leaf 0x20230440841))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x102dfe3fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x12964b276)) (leaf 0x1e62d459893)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1f63d4798b3))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1b635c69853)) (.fork (leaf 0x2022043c871) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x164ec2298)) (leaf 0x1aa33462845)) (.fork (leaf 0xfa1b43582d) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12d82a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x145e84286)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xda1a432825) (leaf 0x2023e4748b9))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1be36c6985b)) (.fork (leaf 0x16625c49883) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2bd)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xea1cc2a835) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x10e615266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 46 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(inc h 38 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 56 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(inc h 34 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 51 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 42 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(start h 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x121e3c272)) (leaf 0x1822c4568a9)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1fe3bc738cf))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1101d1)) (.fork (leaf 0x1f61ec3583b) (leaf 0xb5d64234)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x15deb4294)) (leaf 0x19631c61883)) (.fork (leaf 0x1d61b43582b) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1e6394718c3)) (.fork (leaf 0x14227c4d897) (leaf 0xee5d53a8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x13e675282)) (leaf 0x1822e45a899)) (.fork (leaf 0xd619c31843) (leaf 0x1fe3dc798d7))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1c23646b899)) (.fork (leaf 0x15e27c4780f) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1857032aa)) (leaf 0x19a32c6288d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1e23a472869)) (.fork (leaf 0x1d22e454889) (leaf 0x10960b414)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x13165b27a)) (leaf 0x1ea2e45a895)) (.fork (leaf 0xba1542681d) (leaf 0x1e634c59873))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3646a895)) (.fork (leaf 0x19226444809) (leaf 0xc658523e)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x16ced229c)) (leaf 0x1d232463889)) (.fork (leaf 0xe21bc3384f) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1de3a473867)) (.fork (leaf 0x16a2a4528a3) (leaf 0xfcdf23e2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x14c691520)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1f63cc6d8bb))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13e2644b893) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x19e31c4784f)) (.fork (leaf 0xee1cc33837) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x113e2043e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 32 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 49 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 40 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 20 0 0 (by decide)),(inc h 60 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 36 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(inc h 53 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 44 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x117e2826c)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xea15429845) (leaf 0x1e23b4728ad))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021e434839) (leaf 0x1ba36c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1478de)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ce1dc33827) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1422644b889) (leaf 0xe65c5388))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x13f8ce)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xfe17c2781f) (leaf 0x1fa3d4798b5))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee3646b897)) (.fork (leaf 0x15a2444688b) (leaf 0xcbd9031e)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1518f2)) (leaf 0x19e3346584b)) (.fork (leaf 0x10a16f) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee39c53867)) (.fork (leaf 0x15e2a4538a3) (leaf 0x101dfc260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x13b846)) (leaf 0x1762d459893)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ee3d4798e3))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e635469893)) (.fork (leaf 0x2022043f879) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1626bd296)) (leaf 0x1aa334648c5)) (.fork (leaf 0xfa1b435865) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea394718a5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0xf45e1258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x143856)) (leaf 0x1f62f45d89b)) (.fork (leaf 0xca18c22825) (leaf 0x2023e47b8e9))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1be3746d85b)) (.fork (leaf 0x12e25449883) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2b5)) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1d439835) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1762bc558a3) (leaf 0x10d613266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 29 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 50 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(start h 2 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x11fe38270)) (leaf 0x1822c457831)) (.fork (leaf 0x1b21642a849) (leaf 0x1de3ac7386f))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1e234466891)) (.fork (leaf 0xf61cc2d83b) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x15b6af292)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d61bc3686b) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ce394718a3)) (.fork (leaf 0x17627c4d81b) (leaf 0xecdd2254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x13be704de)) (leaf 0x1722dc54839)) (.fork (leaf 0xd619431823) (leaf 0x1f23dc798d7))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19e27c4788b) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x181efc2a8)) (leaf 0x1a2334658c5)) (.fork (leaf 0xe618c29833) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1722a452889) (leaf 0x107607262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x12f65727a)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1f63cc69873))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ba3646a895)) (.fork (leaf 0x13224444809) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x14e86c)) (leaf 0x1ce35c63847)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xda19416825))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1662ac51883) (leaf 0xfbdf025c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x149e8c516)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0xe05b9370)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x19e32c6384f)) (.fork (leaf 0xf21dc39837) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xc214426811) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x111e1c436)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 31 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 48 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(prev h 39 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 59 7 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 36 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(prev h 43 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x11be3026e)) (leaf 0x1822c4578ad)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1e23bc758e7))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c234467851)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1ee3cc738e3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x156ea6290)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xf21a433849) (leaf 0x5b036))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1b22e44c889) (leaf 0x1298a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x140850)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1021842c821) (leaf 0x1f23d4728b5))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x11218d) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x17aeee2a4)) (leaf 0x1d633c658c3)) (.fork (leaf 0xea1cc31853) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x103e003fe)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x13c8c8)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xc21742d81d) (leaf 0x1ea3cc59873))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e636c698c3)) (.fork (leaf 0x20220438841) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0x165ec4298)) (leaf 0x1ce324638c3)) (.fork (leaf 0xe21b43282d) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea39452865)) (.fork (leaf 0x1822844f891) (leaf 0xf85e925a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x144858)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xda19422825) (leaf 0x1fa3ec758db))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1b634c6585b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1a233c6388f)) (.fork (leaf 0xf21d42a835) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1d638c6586b)) (.fork (leaf 0x1622b45282d) (leaf 0x10fe18268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 30 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 47 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 57 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(inc h 51 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x13a844)) (leaf 0x1e22c456891)) (.fork (leaf 0xf617c2d853) (leaf 0x1fe3bc678af))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021f43d875) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x15eeb6294)) (leaf 0x1c632c61883)) (.fork (leaf 0x1d61ec35863) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1d639c718a3)) (.fork (leaf 0x1be27c4d897) (leaf 0xf05d9256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1428d4)) (leaf 0x1722d44c839)) (.fork (leaf 0xe61ac31843) (leaf 0x1fe3dc738d7))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f23646b859)) (.fork (leaf 0x1a224447889) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1887092ac)) (leaf 0x1da374688cd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1d239454869)) (.fork (leaf 0x15e2b45588b) (leaf 0x10a60d418)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x13365f4bc)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xfa1742681d) (leaf 0x3e87b0f41e634859072))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19623445883) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x16fed829e)) (leaf 0x1b234464889)) (.fork (leaf 0xde1ac3382f) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1d239c63867)) (.fork (leaf 0x1ca2d4528a3) (leaf 0xfedf63ea))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x14d693524)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ce1a433847) (leaf 0x2023f47d8f5))) (.fork (.fork (leaf 0x10613f) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ae27c4c897) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x104177) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1622bc5388f) (leaf 0x114e22442)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 49 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 61 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(prev h 37 4 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 54 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 44 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x13683c)) (leaf 0x1de2c45788f)) (.fork (leaf 0xe616c29843) (leaf 0x1fa3b4758ad))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x108177) (leaf 0x1ba36c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x14f69728c)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ce19c31847) (leaf 0x2023f4768dd))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0xe45c1380))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x13466127c)) (leaf 0x1722dc598a7)) (.fork (leaf 0xfe17c2d84f) (leaf 0x3e87b0f41e6388690b2))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19623c45883) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1508f0)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1de1bc3584f) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1de39c718a7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0xffdf825e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x125643274)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xb614c2581b) (leaf 0x2023c4768d1))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ae35469853)) (.fork (leaf 0x1021fc3d83f) (leaf 0xb956b236)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x160eba296)) (leaf 0x1ca324628c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0x15222414809))) (.fork (.fork (leaf 0x103145) (leaf 0x1e639c718a3)) (.fork (leaf 0x17e27c4b81f) (leaf 0xf1ddc256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x141e7c4f6)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xd219431845) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1c23646a899)) (.fork (leaf 0x1a224446889) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1578fe)) (leaf 0x1da3446688d)) (.fork (leaf 0xf21d439865) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1762b4558a3) (leaf 0x133836)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 29 0 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(inc h 45 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 37 6 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(inc h 33 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 50 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 41 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1388c0)) (leaf 0x1622bc56831)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1e23bc738af))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1ec3585b) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x149862)) (leaf 0x2023045f8b1)) (.fork (leaf 0xe21a432829) (leaf 0x6a054))) (.fork (.fork (leaf 0xca12422843) (leaf 0x202384688a1)) (.fork (leaf 0x1b627c4d893) (leaf 0xea5cd252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x13ae6e280)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xe619c32863) (leaf 0x1fa3d4728b5))) (.fork (.fork (leaf 0x102139) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x15e2444788b) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x17def42a6)) (leaf 0x1d633c6588b)) (.fork (leaf 0x1e61ec3b873) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1d239c728c9)) (.fork (leaf 0x15229c52889) (leaf 0x105603262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x12ce52278)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xba16c2a81d) (leaf 0x1f63dc79873))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ba35469895)) (.fork (leaf 0x14622c41803) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1686c929a)) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfa1b43282d) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1822844f821) (leaf 0x12e82c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x148e8a288)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xea19422825) (leaf 0x1fe3ec798eb))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f636c6585b)) (.fork (leaf 0x1aa2d44a893) (leaf 0xdedb624c)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1be3446788f)) (.fork (leaf 0xfa1d42a835) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x17a2b45282d) (leaf 0x110e1a268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 39 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 58 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 35 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 52 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(inc h 43 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x13783e)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1aa15429815) (leaf 0x1fa3b4728ad))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1f63cc6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x153ea028e)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xf21a433865) (leaf 0x85))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1422644a889) (leaf 0xe75c7250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1376674cc)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x10aa13) (leaf 0x1ea3cc72875))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ee35c69897)) (.fork (leaf 0x19a2344580d) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1776e72a2)) (leaf 0x1d636c668cb)) (.fork (leaf 0x1021c428831) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16e2bc548a7) (leaf 0x102dfe260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x128e4a276)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1f63d4798d3))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1b635c69893)) (.fork (leaf 0x2022043e841) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x14c8e8)) (leaf 0x1ca354668c5)) (.fork (leaf 0xfa1b43584d) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1da3a4728a5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0xf5de4258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x145683286)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xea1b434865) (leaf 0x2023e47a8b9))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x13625c49883) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x2bb)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ea1d439865) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x10de14426)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(inc h 46 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(prev h 38 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(conC h 4 (by decide)),(up h 122 [121, 114, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 56 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 34 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 42 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(start h 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x12163b272)) (leaf 0x1e22c457831)) (.fork (leaf 0x1b21642a819) (leaf 0x1de3ac678af))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x1f61ec3585b) (leaf 0xb5563234)))) (.fork (.fork (.fork (.fork (leaf 0x109121) (leaf 0x15d6b3294)) (leaf 0x1a631461883)) (.fork (leaf 0x1d61b43584b) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1d6394718a3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xee5d5254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x13de74282)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe61ac33863) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x184f022aa)) (leaf 0x1a23346584d)) (.fork (leaf 0x1e61cc29833) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1d22c454889) (leaf 0x10960b264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x130e5a27a)) (leaf 0x1722d452835)) (.fork (leaf 0xfa1742a84d) (leaf 0x1e638c59873))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1b235462895)) (.fork (leaf 0x15226444809) (leaf 0x11f88e)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x16c6d129c)) (leaf 0x1b232463889)) (.fork (leaf 0xe21bc3584f) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x15a2a4528a3) (leaf 0xfcdf225c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x14c69128a)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1f63cc7587b))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x114195) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de33c6388f)) (.fork (leaf 0xfe1dc39837) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x113e2026a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 32 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 4 (by decide)),(inc h 49 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 40 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(inc h 60 6 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 36 6 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 53 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 44 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x11762744c)) (leaf 0x15e29c4782f)) (.fork (leaf 0x101153) (leaf 0x1e23b4728cd))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021e43a859) (leaf 0x1b235c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x14785e)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ce1dc33847) (leaf 0x2023fc7b8bf))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13225c4a889) (leaf 0xe65c5250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x13f84e)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1be17c2d81f) (leaf 0x1fa3d4798d5))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x151872)) (leaf 0x19e3346588b)) (.fork (leaf 0x108a0f) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1de39c53867)) (.fork (leaf 0x1131a5) (leaf 0x1308b0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x126e46274)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1f63dc7a8f3))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e6354698c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x161ebc576)) (leaf 0x1ca31461845)) (.fork (leaf 0xe21b43582d) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1da39471865)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0xf3de0258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x142e7e4fa)) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1ca1d432863) (leaf 0x112a23))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1b23544c859)) (.fork (leaf 0x340580a012223846010) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x2b3)) (leaf 0x1da3746684d)) (.fork (leaf 0xfa1d439855) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1d62b45588b) (leaf 0x10ce12422)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 29 4 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(bitC h 40 0 0 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 33 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 50 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(prev h 41 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(start h 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x11f637270)) (leaf 0x1822c457891)) (.fork (leaf 0xf21642a849) (leaf 0x1de3ac738af))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1c234466851)) (.fork (leaf 0xf61cc3583b) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x15aeae292)) (leaf 0x2023045c8a1)) (.fork (leaf 0x1d21a432829) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12a8a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x13be70280)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xd619431843) (leaf 0x1f23dc798e7))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15e27c4788b) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1816fb2a8)) (leaf 0x1d636c6584b)) (.fork (leaf 0x1e61ec39853) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1622a452889) (leaf 0x106e06262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x13d8ca)) (leaf 0x17a2d459835)) (.fork (leaf 0xfa1742d81d) (leaf 0x1f63cc698b3))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x18628c41803) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1696cb594)) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1da1b42682d) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16629c51883) (leaf 0xfb5ef3dc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x149e8c288)) (leaf 0x1f62ec5583b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1fe3ec758bb))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1aa2d44a815) (leaf 0xe05b924c)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x19e32c6388f)) (.fork (leaf 0xf21dc39867) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x111e1c268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 31 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 48 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 39 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 59 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 52 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(inc h 43 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x11b62f26e)) (leaf 0x1622bc568a9)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1fa3b4668ad))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1c234467891)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1de3ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1566a5290)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xe21a433849) (leaf 0x5602c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1b22844c889) (leaf 0x129822))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1386694d0)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1021842f821) (leaf 0x1f23d4728d5))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x10f18d) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x17a6ed2a4)) (leaf 0x1b633c658c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x103e00260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x13c848)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xc21742d84d) (leaf 0x1ea3cc69873))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e635c69853)) (.fork (leaf 0x20220438861) (leaf 0xc05792f0)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1656c3584)) (leaf 0x1ae324638c3)) (.fork (leaf 0xe21b43284d) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x14227c4c821) (leaf 0xf7de825a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x146685508)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ca1d436865) (leaf 0x1fa3ec798bb))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1a62cc49883) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf21d432835) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1348b8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 30 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 47 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 38 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 57 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(prev h 51 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(prev h 42 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x12363f272)) (leaf 0x1822c456831)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x1de39c6786f))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x104a07) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x15e6b5568)) (leaf 0x1a632c61883)) (.fork (leaf 0x1d61bc3582b) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1d639c718c3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12b8a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x142854)) (leaf 0x1f22e45a899)) (.fork (leaf 0xe619c31823) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23646b899)) (.fork (leaf 0x16224447889) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1568fc)) (leaf 0x1ba344668c5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1d239464869)) (.fork (leaf 0x1762bc568ab) (leaf 0x10a60d264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x13365f27c)) (leaf 0x17a2d452835)) (.fork (leaf 0x1ba1742a81d) (leaf 0x3d87a0f31c434859072))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x13623445883) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x16f6d729e)) (leaf 0x1d232462889)) (.fork (leaf 0xde1ac3384f) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1d239c638a7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0xfedf625e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x14d69328a)) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1ce1dc34867) (leaf 0x110a1f))) (.fork (.fork (leaf 0x10113f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16e27c4c897) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be33c4784f)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1622bc5588f) (leaf 0x114e2226a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 32 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(prev h 49 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 20 0 4 (by decide)),(pinD h 61 1 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 37 4 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 54 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 44 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x116e2626c)) (leaf 0x1de2c45782f)) (.fork (leaf 0x1a61cc2d853) (leaf 0x1da3ac6686d))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021e43b839) (leaf 0x1de3ac678cb)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x15069928c)) (leaf 0x1822fc5789f)) (.fork (leaf 0x1ce1dc37867) (leaf 0x2023fc7d8df))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1288a0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x134e6227c)) (leaf 0x17e2dc59897)) (.fork (leaf 0x1be17c2d84f) (leaf 0x1f23d4798b5))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1be3646b8c7)) (.fork (leaf 0x19626c45883) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1736df2a0)) (leaf 0x1b633c668cb)) (.fork (leaf 0xde19c2782f) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ca2b452825) (leaf 0x1005f93f0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x125e44274)) (leaf 0x16e2d459893)) (.fork (leaf 0x1b61ec2d853) (leaf 0x2023c4748d1))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021fc3785f) (leaf 0xba56d236)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1616bb574)) (leaf 0x1ca334628c3)) (.fork (leaf 0xe21b435865) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x10c145) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x12c828))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x14267d4f8)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1ca1b432863) (leaf 0x1ee39c5b877))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1b235464859)) (.fork (leaf 0x1a228448889) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x18c7112ae)) (leaf 0x1a23344684d)) (.fork (leaf 0xf21d439835) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f63b47586b)) (.fork (leaf 0x1762b45588b) (leaf 0x10c611266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 29 3 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨(up h 41 [45, 57, 105] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(inc h 45 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 37 7 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 55 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 33 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(prev h 50 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(prev h 41 6 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(inc h 62 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x11e635270)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xc21642a849) (leaf 0x1fe3bc758e7))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1a233464851)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x159eac292)) (leaf 0x2023045e8a1)) (.fork (leaf 0x1d21e434865) (leaf 0x72064))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1d639c728e3)) (.fork (leaf 0x1b627c4d88b) (leaf 0xeb5cf252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x13b66f280)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xce19431823) (leaf 0x1ea3946a8b5))) (.fork (.fork (leaf 0x10a139) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19e27c4888f) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x154878)) (leaf 0x1d636c658c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1d239c72869)) (.fork (leaf 0x1722a453889) (leaf 0x105e04406)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x12de54278)) (leaf 0x3642e85b0b416628849032)) (.fork (leaf 0xba16c2681d) (leaf 0x1ee3cc59873))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1aa34c62895)) (.fork (leaf 0x14624c41803) (leaf 0xc357f23c)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x168eca592)) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1da1b43284d) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x14e29451883) (leaf 0xfadee25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x14968b288)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1ca1d432825) (leaf 0x1fe3ec798bb))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1aa25449815) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1a233c4784f)) (.fork (leaf 0x1ea1d432855) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xc214426849) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1da2f45682d) (leaf 0x11161b268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 31 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 48 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 39 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 35 7 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(prev h 52 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 43 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x11a62d26e)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1aa1d42a845) (leaf 0x1da3946686d))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1da3ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x148860)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xd219c32829) (leaf 0x87))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1be35c6789f)) (.fork (leaf 0x1b22644a889) (leaf 0xe7dc8250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x137e684ce)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1021842f859) (leaf 0x1ea3cc6a875))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee37c6b897)) (.fork (leaf 0x19a2b44680d) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x152874)) (leaf 0x1d63346588b)) (.fork (leaf 0xee1d439853) (leaf 0xba15426845))) (.fork (.fork (leaf 0xda14426845) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1035ff260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x129e4c276)) (leaf 0x1762dc598a3)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1f63d479873))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e635c698c3)) (.fork (leaf 0x2022043c861) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x164ec2582)) (leaf 0x1ca33462845)) (.fork (leaf 0xda1ac2682d) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x104147) (leaf 0x1d2394628a5)) (.fork (leaf 0x1822844f899) (leaf 0x12d8aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x145e84506)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1ca1b434865) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1be36c6585b)) (.fork (leaf 0x16626c49883) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2bf)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ea1d439835) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x10e615428)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 30 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(prev h 38 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 34 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(prev h 51 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 42 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(start h 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x12263d272)) (leaf 0x1622b454831)) (.fork (leaf 0x1b61742d853) (leaf 0x1fe3bc738af))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1121d1)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xb6565234)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x15deb4566)) (leaf 0x1a631c61883)) (.fork (leaf 0x1d61bc35863) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1e6394718a3)) (.fork (leaf 0x1be2844f89b) (leaf 0xeedd63aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x13ee76282)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xd619c31823) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1c23646b859)) (.fork (leaf 0x12223c46889) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x185703604)) (leaf 0x19a32c6284d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x109e0c264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x13e84c)) (leaf 0x1ea2e45a835)) (.fork (leaf 0x1ba1742a84d) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3646a855)) (.fork (leaf 0x1922a444809) (leaf 0xc6d8623e)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0x14f86e)) (leaf 0x1a232462889)) (.fork (leaf 0xe21bc2782f) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x12f82e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x14ce9228a)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ba36c6685d)) (.fork (leaf 0x16e2644b893) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de37c6788f)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1622bc558a7) (leaf 0x11462126a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 32 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(prev h 49 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 40 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 20 0 1 (by decide)),(prev h 60 7 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(pinD h 54 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 44 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x11862926c)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x1aa15429845) (leaf 0x1e23b4668ad))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021e42c839) (leaf 0x1ea3cc6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x152e9e28e)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1722644b889) (leaf 0xe6dc6250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x136e6627e)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1ea3cc728d5))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1be35c698c7)) (.fork (leaf 0x19a2444688b) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x176ee62a2)) (leaf 0x1b6334658c3)) (.fork (leaf 0x1021c437851) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ce31c53867)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1025fd260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x13b8c6)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1ee3d479873))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1b635c698c3)) (.fork (leaf 0x2022043f861) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1626bd578)) (leaf 0x1ca334648c5)) (.fork (leaf 0xda1ac3284d) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xf4de2258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1438d6)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1ca19431845) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ba36c6585b)) (.fork (leaf 0x13625449883) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x2b7)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xea1cc32855) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x10d613424)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 29 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(inc h 46 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 38 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 56 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 50 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(start h 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x139842)) (leaf 0x1e22c457891)) (.fork (leaf 0xf21642a819) (leaf 0x1fe3bc758cf))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1e234466851)) (.fork (leaf 0x1f61ec3985b) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x14a864)) (leaf 0x18e31461883)) (.fork (leaf 0xda1ac3182b) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1b627c4d81b) (leaf 0xed5d3254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x141852)) (leaf 0x1f22e45b899)) (.fork (leaf 0xe619431843) (leaf 0x1f23dc798b7))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1b235c6a899)) (.fork (leaf 0x13e23c4580f) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x15587a)) (leaf 0x1ba344668cb)) (.fork (leaf 0x1e61cc31853) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1d239c64869)) (.fork (leaf 0x1d22a452889) (leaf 0x1328b4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x12fe5827a)) (leaf 0x17a2e45a835)) (.fork (leaf 0xc21742a81d) (leaf 0x1f63cc59873))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ba3646a855)) (.fork (leaf 0x15224444809) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x14e8ec)) (leaf 0x19231c62889)) (.fork (leaf 0x10616d) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1d239c71867)) (.fork (leaf 0x1c62cc51883) (leaf 0xfbdf03de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1458da)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1f63cc758db))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x10e195) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de37c678cb)) (.fork (leaf 0xf21dc33837) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1358ba)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 36 4 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x11c63126e)) (leaf 0x1622bc56891)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1e23bc758cf))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e234467891)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1f63cc758e3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1576a7290)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1d21e434867) (leaf 0x6604c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023846f8d9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xe95cb252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1408d0)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1f23d46a8b5))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x11718d) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x153876)) (leaf 0x1d636c678cb)) (.fork (leaf 0x1e61d439863) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x131832)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x12be50278)) (leaf 0x16e2cc51833)) (.fork (leaf 0xba16c2a84d) (leaf 0x1f63dc798d3))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1e636c69893)) (.fork (leaf 0x20220430841) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x165ec4586)) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21b42682d) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ca31452865)) (.fork (leaf 0x1c22844f891) (leaf 0xf8dea25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1448d8)) (leaf 0x1762cc5589b)) (.fork (leaf 0x1ca1b432845) (leaf 0x1fa3ec758bb))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f636c6985b)) (.fork (leaf 0x16a2644a893) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1a233c6384f)) (.fork (leaf 0xfa1d432855) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1d638c5586b)) (.fork (leaf 0x1da2c45688d) (leaf 0x110619268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 30 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 47 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 35 3 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 4 (by decide)),(prev h 51 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x13a8c4)) (leaf 0x1622b448831)) (.fork (leaf 0x1b617c2d853) (leaf 0x114a27))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021f43d86d) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x15eeb656a)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12222408809))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1d639c71863)) (.fork (leaf 0x1be27c4d88f) (leaf 0xf0dda256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x14167b284)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xe61ac31823) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1b235c4c859)) (.fork (leaf 0x14224446889) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x188f0a2ac)) (leaf 0x1ba3446688d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1de3b47586b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x10ae0e264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x133e6027c)) (leaf 0x16a2944a835)) (.fork (leaf 0xc217c2d84f) (leaf 0x3e87b0f41e638859072))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x13623c45883) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1706d929e)) (leaf 0x1d234464889)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1d239c53867)) (.fork (leaf 0x16a2b4548a5) (leaf 0xff5f725e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x14685c)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ce1bc33863) (leaf 0x2023f47d8dd))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x105177) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1de2c4578a7) (leaf 0x11562326a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(conC h 9 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 49 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 41 4 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 61 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 37 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 54 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9c2218c2c5042a0ada217c79b101910a614787790f8a1dc2213cd2512d22a6a210caa31bfe2a8220ecd19010a0b1407a44198966105e2fa85b4882717dc6648d1c88132aac204441195e22bac69a440f88ce113c206c403080a0992205c3eb14fe102655782888803205c6ed881087ff12a42608ca707e50fee08e811f04e90fde6c7888087eb32a42de43f392a22e8c5b243ef947a290413843eb9a4629ec11a8a7e8797346423a83bd80f603c21ddcd1908ea022407843b988020ffc13243b7879a0f4c13a43b3a392476218dc31b20750ec618d903887430c6c81b439d863640d2167c2cf1ea50e561678f5087270b3c7a74391859e3d321c7c2cf1e950bfe17f8f44870b0bfc7a1437f85fe3d021bcc2ff1e7d0db617f8f3c860b0c14793436b860a3c921b4c3051e450d9e1828f2086cb0c1478f4363862e3b1a1b0c3171d890d7e18b8ec286bb0c5c760435b860e3a92187c30f1d290d561878e9286230c44743431986223a12181ce7706320c0c7344353863239921a7cd130f110d2e68986ec8693344c34c43419a2a0d5219ecd110679056e688815a80873444021433788be113a19ac79510290cbe3ae875f1a690ca64a78ba316cd01ae035826486474134827832192da349218dd02f000240c2189c89d113e22844518289145228b469a430d80f601ca185c7091a490c1678d828f1e390bfe79c87a11e750bee7948d6f1e550bce7aa8f57033b06743e08d1a859f3d1c1538f4881fb03f4778400b80163c0477882f300160c5418b8f01059e3adc7638ed900163c0c7708eea85e73b2c6b28ecc859f3bc47568d591d5d002e18d82fb062e3b2418a8ebb06263aac1878e9b061a0bcc17f830506160b3c00591d723aa38aa005c00b1c710b3e1678e4686170c2c7284305860a397a17fc2ff1cdd0bce1798e7e861b0c3474642fb862e0c54183830f06223b7476f8ecd1d8e3adc75c8eaf1d4e3a54743832106060bec7338e691cc6395c0938e54864339dc39d8e7286373b8477743198632394c1458e5486330bec72b43179d7a0a8c75f4315860e0c4c7544307862a0c5c183830305f639e473d8e731cce39a47318e570236395218bc3111d110c561878e9686270c4c188830d1d150c4e1878e9886233a040018e82861f3a3c1468e90861b0bcc1838e7c85e70bfc1798e6c85ff0c1417f8e5c860b0c2c1828e4e86170c2c18691d523a638a2186c00b1c6d0c2e1678e44860f0bcc1818e6a85e70bfc1798e5a85ff0c1417f8e4c860b0c1418391d323a2389a183c00b1c690c161678e4286070bcc17d8e5885e70bfc1798e4a85ff0bfc18191d1239e3892181c00b1c650bfe1678e4085f70bcc72482fb05fe47348e58e2085ff002c71742fb859e38f2179c2f305f6473c8e68e2285f7002c71842f39c7e0b3e68a8e3a801734447164009801236fc00542c7801236f400542af801236ec00542ad801236e400542a9801236bc0054007801236540054005800a351400342a7800a350c00342a3800a35040034003800a34fc0034001800234f4001428f800234ec001428d800234e4001428b800234dc00142899a2e344c69842759a2a344469742719a26345c69642659a223454695426399aa002a12dcccf0015094e624800a848b311c00542439646002a120c981000d08f64bf8006847325f4003423792f6001a11ac979000d08ce4ba8006846325cc003422f92e2001a116c96f000d089e49d8002844724dc001421f926a000a109c93100050846494800a8407248c00541f58f6a001a0f8c7b3000d07b63d8800683d71ebc00341e98f5a001a0f3c7ab000d07963d4800683a31e9c00341cf8f4a001a0e6c7a3000d072e3b4800283931d9c00141bd8e3a001a0dcc71b000d06c638c800683531c5c00341978e2a001a0c9c713000d061e3888006830b1c3c00341838e1a001a0c0c70b000d05fe368800282fb1b3c001417b8d92001a0bcc6c7000d05de362800682eb1b0c00341738d82001a0b4c6bf000d056635e800682871aec003413f8d72001a09ec6b7000d04ee342800282731a0c00141378d02000a09ac67d0005049e33d8002823719e40014119800e19dc0024117800e19d40024115800e19cc0024113800e19c40024111800e19bc002410d800e19b4002410b800619ac0004109800619a400041078006199c00041038006199400041018006198c00040ff8006198400040e98012197c00540e78012196c00540e18012195c00540d58012195400540c78012194400540ad8c920022055c645001102a63038008814f164c00440a58b220022051c49d0011028624d8008813f0d94002409d86c6001204dc35f000902661ae8004812f0d6c002409586320002049c3110001022e183800880fb0c14004407783060012038c17f000901be0be800480db05ec002406b827a0002034c1370001019e056800480cb02a40024063814e0012030c0a50009017e051800480bb027c002405b8136001202ac06900090146033800480930194002404780c60012015c05f000900a602d8004804f00ac000402580520002011c025000100860028023000d007e0028021000d0076002801f000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x346a0ecc1d91a3507560ea8d1a83bb077468d4665851e1dc213bc2771a390c26003830884f709ec68e43c1878234821d6c3ad1a3d0eae1d58d1e874f0e9c68f46638fde346a330c7f11a35197e4e78d1e8cbb1fac68d465b93a2347a32cc2c71a09195e4ea8d1e87930f2469043bf877e3482325caa11a4918fe54d8d248013002468645b78b6e34a2210c4211a490da614686dc86bf002432543119a361efc60287ee808330542ae8b62807f010401f8d1f0d2e346a05cc36901723c3c7888f071e0a3b8468c81251de23bd47728311018b3b2c0628ecc81730d7c778863f1a323b8477283111d9602e476646558412194e17382bc83af437428890de819b075c68d40c9819a0324132465188da2bbc228464f9f12208c7c544ad895a0992312c0090c4a192a326c81b0669192620081cf103e0a22323cac3159234d2028c05104e919166158bef1c0a2f9a2ecc5d91ce90d7e1af8ef88b5f16bc8ce46438b5e466a31fc35f1df516a62d48ea08b4b1694758463d983a2fba02acd1f007601541d346339a46254c57e8a7a8c47274c68f461f849635c412745758b0a15d4699461d9a46119c2368d1f12a62a0a30dd177185a45e2308d09d07aa427a307cfd9114a3f6a306d0dd1562437a305cd1f074a02741d3460990620814144800504e9181e80a82eb202518167f38fe91fb23f6c7e68d911f89180e4478d1c88af11346af845687530ea468f45f79a3203c46ad80ee8bdf347c1d68d490751170620685c08bd3033c31682bc8af334841b884850af1179e5568aa91a6917965218417882e34a22f1cd1901f2352407a41918b0206442a245df932e177634889d08bb71f143e5827085d70bac48d8d1c893b0b24159422b845608a41324487890a121c216c7070e910f1624e8d28840f346c2a5820703b10d863cf880c86b730ac217431782ae092218acd1f02d205e44e74307885a2ac46914305878a348217fc7d90fb609c217dc28b0d150b3e3ea87cf04e1055e0ab87871a3503f65248a4504e1035e84e83e5213d002e17d85db059e0bfc1878f37060a0d841ad800b060e0c5418b8f171e0a3c647658ee101fa3b2c7828e9d01ae346207ecea51d7203f47668f070e6a3aba07ecec71d6a3b1476d8eeb01fa3bf21adc35b1daa3b8477443619dc20d847758eff00163c622edc2f31ec10bee7ba8f730bb63d8c17d8f648bb70c3c7998385072a0dae1798f5e861f0dac2ed835f1dfe0c3c1b08eec8bb73c541af8ef91de23c4c7838d691e090d7e1878ee11dd10c461818ed0861f0c0c1ad8ed686070d7c2ed85dd061e0c442ec83028bbb16a475145db8b4a3aca2ecce730d6a39c22ebd021000e408a2e9d05b000a41722ddcd2120d20e2c83545b3a216129488645b18b6245bc60b916c8b63347c2d8916d183245ba2d8cd1b22da15ac8b745afa33215748cb45aba3720b1c8dd4363a38200248e1436186b63b6c1b185a5062a3ada1adc3610b5616a41ad45ab8b4a3ad22d4ce9d1a32021c74f45a79fb20a7c7ed45a59d5a0c2c75745a3854609d22d0c7951025167e57d8af91a69166e0008377064e0c722cccbff17d9164e5fe8bec8b2310bc138458f9022073c0bd82888b1b2d9c6fc8b688b17061c0dc874a8b1329e469141cf901a073c40842739a3a05ac139427d84fa34722c3c5bb1a51160e395857d921e1d222bccd21076e09d402683c68ae32cc459982708acf1fb468d455d8bae34a22a1c0cf090a114229fc20b041a099229ec5490aa634ca29dcd55049914e6140814f049d087610e81ad0c620b9c15845378502082c0a2824e817702ec05f82648a6b12fc25e82648a67152c2aa8d328a5f348425283c88a57289c51882888a53348c53f8df91501060e3a681830e91149e1db83a68a4b0acc15e8d9311dd09e653d8d2284e70a0413d406d84e609e40368523850609d2290c08501e1147e8a88ba722a514765638acb0511146e69182890dc210245404519905634d2124c2491aa209320edc7e103b635e40ea4517907a20e469a4515931e09c2289c8151b86204a288cabf15720a22287c78116d900be0178d188a1b2a7c6924505967a2cec13843c387863482281cf8f1f4914067ec82871fb513fe4b484fd954a373454f41cb9506348a0bfc17f039609c227dc4a9087913e65528dcf154513de3bd877089eb06040c9874e855b4604156918289e7362415944f18ef609c2277c289129a2a0a276cd25161a1082275c4511b521132271c7bf17d9135685c90c889a7445c1549118896b468c25a44c99b5616f2262c8991a39130e25485b6898334842c083c288f311e48d644b588f246aa253cba1173e34d2252cb1b1a49122e251848a88932454487891f0892347224ec5bf1b0e16d224dc49b0e9d08de68f8237047a273a24dcdc30ea1126668d87ed03ce1faa24bc781051112566908581078912464258770891f17542dd448b9a5217d421e4473998611ca244c81d1029120640e88211a6911e68d382af235111ce3cf888e88df1f245f7444b8f3209c2224c2210561111e3df8bf2888b20346ef880e86830c841a0444383720a22220cd1b0fd6377c3f4443d9a52083c21e440b8816348a21ec5d10b790f1e69083c71b3a0f0a1e3c3c71a4110ee2428d20887316e4694436f86ea0dbc132408981121bac6914437953608c455044358f3a)) (q (ReplayFast.packedGroup 6 0x1ba427747ad88120a244a6867c8f172ff4593878a8f5717542db47a98aa206423d3c70306d115ce2b985448f4b1efc3eb849d1a351e8e16082dd056d1e3668e879f0e0e330c301478b8e1a1c7237dc6fb1a391e266918ca70c651e1e4de89bb16d51dfe05e80c104c90cce4ac83331a451dce68f8557007a0e923b8c2710ece0bea3b7c7970d151c4611087108edb2fdc5f8476b91ea1eec477412f9a3607646b681de825b04bc0968d328ed334a42ae820f0b0d1d9e3e887cd04e11d8e69a84a7181a2d9a3afc1830e9a05e4386475585ca0af23a1c7c70f8609c23a0c69105f51cfe175830b0e911cf60b7866c8e770e9c6cc83aa8dbb348c3718ca70db91cbe0c281b10e9d1c7e3e184f68dbb348c4a986dc8e3b2dac5b4894f0e371e0c144471996562cb41384717928e000238ac8f50f9223ba37dc6fb11421c4e2628ddd0d0d1c4606186ec8e1f099429f81408e1b2e8c5d282888e171bd435146e78f922ffc5f944ad86f6030437344ab895612b2290cd1905a6148217ac2e305ea34ca384c0310182063c33346f791de08844858d1c8de334a42e882190b6d1bbe68c82d300f203c20f9c4bb097209920f7c1ef03e609d2376c2e50592063415e46eb9a360b4c0a480cc8dcf00cc0d586668dcb1c841b4447b88f62bf469144778dca2bcc23b8d228dcb2bdc68f46dd9a462bbc13c46dba266451a1ced12722060e7236cd0e121e11b5e85f90d08dab4284859463ba0f6423a1bfd07b21250d761ae837e8c733f7c7f946099fbe3fe2300c38f1f9117fe7d98fc88bfb3ecc7e7436f86de3e92179c2f31f01175e7b48f808ba70bcc7bd45bb9ed23dea2d8c5ab0bae3fd22d5c3b90ba63f821dcc38f0b763f2a1c7c38f0b623ed21c7c36f0b563e9a1b7c36d071e3e421b6c2f306da3df2186c28d00260ee418642f386ca0bcc7b5402d801e0034145805306de00b22d7c82904021822248c7cd165a0a3c3cd877d092116a661f878a8927332c378430199f628d20b0c30102c10d6624983588267124c0994045892601122d2c6010bfd0d16300834486af18ec2fe43538c760d5a152c63b0549057631c815c86070c0c77a83530b523c321b2c30306ca169477b42ad855a16ba2ecc5d90b5d1b4e8a6915e8da3453c8ae46cfa29a4572366d12d227d1b2e896913c8d9343ec1d846c7a1b243b2362d0db21d51b0e86c90ea8d8342e486546bfa13242aa35ed09b21591aee191908686373ffc18d46b9a0020c6a35bcfd71fd51ace7ea8fea8d633f5c7f646ad9f5a3efa005c00b1f391aa60058f9a86071aa41818ed28d533b3c7734363a3620d8a1cad1af06c50e168d891b486d746bc8da40b981723e121aac0b91f05002e05c800b1f0d0c3e1aa8f6c81731aa41b58395070a02e41878f348d530d547b8464386aa3dba1b1d1b306c511e68d284788b5f464c2d74607a31e190a156d16b055917668b482ac8a33459c28c45b3a2ca14621d8d10907610e8688383a089a7441426985b32221134e269911c8647412c1914393a0920e4a1c8d04707210dfe821837e8637404418d4379a01e0de21b3d00d06cd0d76804835c8baf3f742e9cfc70b773ec42d8cfa30b573e341c7cf7906db0bcc7b343659e160d4a179c5a905e60e3c1b68f2d1e120d92179c2f31eb116a677985a59d9e3b8a18cce6306310ece730831886c70ecc1b185ab237d0d8e1b191c687670ecc2d285ab237916961b191c4855b0ab48bf85b122e90ab615691888a3314648be85b122e51466156918687630ec42d991148763134c89043a1874216cc88943a189a6447a1cec39d0b66443a1cec4d322350c8e1ce83a1064641621d0c5d320cd0e762dd907487270e4c1ce832320ad0e762e99064872716ec839439187220e4c19190548727174c83143918b7641c21bfc37f07220c8c82943918ba641821bfc5bb20dd0c6e18d837f0c0e407a1bfc5d720590de61d883790c0e40721bcc5d720550d9e1d083670c0e406a1b3c5d720510d761ce835d0c0e40621aec5d7204d0d561aa839301723cc41bf435585e63d721a9c35307220de41b38f2e86a70bcc7ad431986ba16942d4835506320d4c2ec41c1807e34620dfd10108d243fa03bc1bf1a3e070403b852688772ab45548519081105b64c9899908761132036c06d1a39050614781a302da0502353c19b09391876231861c8d470a3437086dc8d3f0a3437386dc8b43206c2d04073851a01e403940b1894a2b342294091851a02c404880728d33346c5ff87870fe114ee140814f0a7614e227bc28f09ed0be617582f8883310646944697905208047838f050eb618240948d188b7b0acc6bd82b68b7334a42de8dad0b7110de21b8d24815f0a8c05746938b7a34a22dac5b51a5116fe2df8d288d17225c68e468991263472343c8951a391a164488d1c8d071fcc68d441b8836348a000c001127d19060028982858f0b1c320468181ea346233fc2a30e3d19f65408d228cf72a8c6924679953a349233bcaa51a4919d653e8d22863b000418e467394fe348a001c0030d950aa61548b248ce3276468f466f93ae347a336c28f0281107e20f8d228847108c691449f8552127a335c2a70f6d19a6146807281df03bc68c40f981f23462078c0f11a3103ce0798d1881ef03dc68c43a5874a347a333c28b00590e8e1d18d1e83130a9c0c441df83be) (q (ReplayFast.packedGroup 6 0x260e0ca819904c9260661582cf17cd25fe3c28bff16c50e2e1c58d2080c3091c030824c92fb34747e1860f1f9a3f8a092cd191dc20492014c02901e5148e140852292f71e045b1497990361e4c40a49779a5217d410785b892eb347444381d1088511ce2398d1c92e7293c529827092e3294c3828368870306bc0068381006602ea435c54d10d518167f486051f863f324b7c70d173102ee13280bb0ccd25b61d9883b051125ae0a481e092cf346c16481d88753347c1d48d97074d25962a78d1e80ab182c02a827492c324d489c495f91ee304432c47338e661cc4138473d83461cf24abc82308010cce19989571a3d2576485860292b3016426049559736376c5ca4087810e34624a5cd1b0aae252a4a6cb651baa2daa4a5c03d0199149e68f83730a4d25064b4800084f7347413d8d5704ed24fe16982468e2f263c38b487d9856264c43e493d92c61432465c7bb0cc120ae68f803d0abe0e923f8c46307fa1f3211cc67102ea08e414447238e461e9a3b5c0f100be03ca102c5470ae508067c48f8b0402081413a4167819a01bc0ec4071848e01c412541239a3e0cac1d641218242048c6994145828a059c33646c99a361e145ff865c8ba7243c3b544c39a52173c2614365806a0664066412586060d940928ef086df175420d431990563ddc68c83191dc2174c28188b706dd06fe0df86c8873b232c0df839c89a706fc26946439056190a1aec47b06b90e4623d83908b5720ac3f885ab1ff10e4e23d83928d7711ec35d435590560d52187c82b061d0bce3f8882b05e502e641580b88c0320ac3f88600877320ac3f883b892771fc441585d28b6320ac3f885b092731fc441585ab1fe51ab641587f106dd0db641587f106d90d9641587f106c90c0e41587f106050e3e41587f1071e3f3a30dc00b0d59176630d85d8855b186c15645198c3614622d9c61b0b651b3646586cc8d97232c36543a1837e0e821d8c1bf21fa0ec249bc8cb225124d6465912a82e305c433649338342069413242bb8572359c15d4931835a06bc132492f8a023f9a496cbf517f634d2495c6751bea19ca494c09f04e9249e68d86831baa159a492cd1908ce248e01980f09243347c019873a923f3f6414e8fda923b347c1e980390755246e1bb837d04c9246637f850c922f065424e40c5818a3462488c1570f0a093a40bc90f102d24364a88288915f45444579152920b0b9c05a82b692031fc4415836d0c9e140a47fc3a711fb0f3c1e88d3291f70214043827890ab34640798d5101ed1a3642a8d2485f71a8434682fa91d701fc141824e91d3055447445219a3200f423a852091d300f42b281e091bf1844848907720fd23762e882150491236e3428deb0c05217e42b885f1a5216f606182c50c5a16f246bcbfd17e12326190852e8d5325245b1400b90561aa446b8f7711a6232400548d786aa002a469c8611ec5232e8918b3f224920ae79481571e551fc618c8d1888f71fc44158d1e837f34640df847b1a3d232618780b88f5b1eb469148c58e461c041b448c3816a066444948bf833622f62bd85448e4f1c9c45dc6ab0e8122e668c80bf059200c407848b78c9e3d9245ac155019922ce06187ec80970664447402f809600bc33348af977a2eec14448ab84e20b3c452c7270d560bea092cf07024a3c1243ac8751731226668f894f0ce208f45b0489788c6116244ac7230e4e09c2188cd1b103e1efc188442984e214143ce84289127014c44748919a3609c42ed87790fd5223e01886669117050c0bb874a91131de432e4127824e046c3a448878e9e04fc3a447c784661f1a38ecd1f05121c744a78883847a19c243ecc05088d21e60cc8d1a90ef08e4117850c90eb08cc5c848738eb21d5c69a487190361e4c40b47ff8ffe19c2436c3db04e901d6046807490d7151c6994869830a06c43a5486790360a22432c19303021d2a1d9cfd9115a3f6a181cee1060509161228d3486330ecc01f831890c741fc84848379f1220dc7c5402b8d0200ac07848619f1207dc7c5485d9a4a102427e842112c61bf4144485b8f2a2e640f8881489fb13f46924855955e1bf43254853a26a4512427c8b105110cfe69189591a220cfa3f4c7e90cc520061b0879f100121267c488311f1521067d78fb6907b0554123483b9fb222c47ed451da1ba147486f41d18d0e07443014839980a2fa241ac1cb035209e2419c95317fa07aa1c1c38907060992416cf8910523e2a415d03d12ae40fa23dd0ff08f64402413c677030e18fa409c95316d9202e3cf8c2b06c220060a188148ff322743fc47ff9b8219ba3b7cd1d113e1dba044c08901e11ff67838f05025204ac13a47fb8cca09c23fcc8a31a691fde86a90e680eb01d433447f3822604340ac858e8fe340f4199903e86a3015c384431d86a20c723f7c169027a1d2a3f6c463089d1fae32e81730cc10c4618887e99ba6159a3f3cc2b06c11f962428456860f0c1c13a47e382b205e43a547e191420a223eec2ef1a651f362298da3089d1ee63dc87bd04e11f2e7db8fcc8c47188c6fa86568f8f090433d44439a4a1c1c325843708861d3a3e2c6e915091f06348827083d72d8c0f58b6a85630ac46bc82b68d1f1a3c17d47b79a3a1e4c44f868a8f6b07d40f2868a8f671d4c6e6874c8f63347c5fe87af92a605d632d81750ce113be691840b0812) (ReplayFast.packedGroup 6 0x19ba14cc29d053209d255bcf9f042e3e82497cd1d1f8a3f444974aa59a52173c1fc85b694f7030c233844e898734a431483f90985203e6948a7b0b6915ae8a290e3101d0496062812488ab119c22a45278ad62a9201dc03b0a4d2ac64b09148954b159455044e3980a138a551c7d30c892a865d18b6a953f18e41ae4a9d9746253254dc22f047a255254cccdf19d634d2475c8eb04e90906692896312aa090427e4a97890a02dc2284455890a02dc22a48b38c5a22ca000c27112e6000254ac40708992a4e0a68140951f34842c08387077d2a360628124948f3ee47e68a46951728ec6924a8589a64252541c5cf0952130c6c585be9503118c05b845294ff26444cb827094fb2ff45b54a7b9b66161a53cc84b109a09c2149c3b7052623f24cacd2315de072a393c9950e4d29de3838aa694e70484096874c94e3021c042867494df2fbc7048bec94db30ac5938bec8e5318b43944a698fb2199252fcb971bfe2e621adc6a506b610041388703111529760cb852894b7068c0d5840c88bb11fc22e845094b31e042c6478d9a3a24543c649e188b627824d1c3671fc63fda407c9a3226911de68c885501f211dc47d42bb84120aea366c829101d0d9e366836686bb1b341ae43798d9a0de235cc6cd0d710c6e366831a941f305c5078d1e94af0f541d34a558fa6243c40844ab8956153c2a24a5181863462526c5cb058d292e1618754947f2ccc4e148419fce18143078840835306a45398a6d047120963ca8825102928e651f8e15147120fe7c4883f1f15291e2808fe2933b1fac4ce8660948b17341634a3f94ea29cc5b04a3994ea29cc5b145598ab2305c68f4a37972238545c94a35922a1e7c44d40d7a13a427c06b886c946337043304a2d83ca1632514c8f311f234d2513ca1b062d28860028288943f017c2f14a1d9a4a10244f186ff0841271e35589c693431c344b18b9a811f023c4d04a1b850a09fc69942b98fae1efc15c82c31a3509ee68e828102d609ea50ccd21079235341824a17a13a14ac84f4a1585d624242184a139a3204742f140db8f3a199206cc0db01b20eaa296cc2b0a5a2fba508c28300fe26da507c56b17fe346a366d00505b2400a05cc6cd017228347bf40b981723e5a506cf891f1636047bb4a0b8c5228261fc87ec940f1e144a98a0596c238545b1475b8eb61d841444a0385a6077a500cd19058a1daa4ffc707110d27f622c846b08ba34ca1decd1904ca1dfc1de46c99a3623d436449fb93262c9c6158bfd17e517de68c8475007a17da4fccb651bee2da227dc4fb1a5127de390872504e127d66908059090a0efa33ccd250c7e382c33c40af95c60e2c227408384ea148c041805b80be018c02d80ae93e718c40d382bc90c33d942eb8d1b1f263e544308f770b7513ce06182c9056b13cc15a49f18ce61f0c234c4691a3d27be167880c8eab08243aa49ed9a36206c3c0866093d72c344f4c4a508a1279e3cf8c2b17212796042824693c73494204828912c619da357c6af077d27862328d328e530b1406182b28d6f1ca435b8d18938f24541b049c59fb20a647ed42b98566358415c46b7858a0aca358c6b70d623f647ed8fd11f8a36447e149bd93522fa249bc2c5126b085415e425b96c6096c5b348ff8aba25da444d09d213e18445178d1e8d97223c68d828b0cce09c401f888888f7347c29e88fe87630ec423d439187621b2a1b3c36707210d561aa8f968d9b02e47cc447b926a1b321d0c93522750e4e1d090e121e90c8e1c9847b06464222428c3932109134e1c990828743134c49b40d3a1f20e82068c0d101a50b6616c8d188def21443e488f50ded262e08889c4930315c44e341098212262a495c10301fe26a44c048e98c620b1406181a70ea91ef608489bc8e4f1ef4393489385a623a23d2c0b311251cf63e987a48e2318b438846e5909a1b8c37245df8bbe347a20ecd1908c61072186c00d061910a608584288e47294c39144b7896e1cf23e1c92b1a45012e05f804a8c47188c68f46f590961de43e186648dbf213437a86df0dc91cee39d8d1e93bf18bc2ae85868697021c1a5433d86660cf219dc3331a220cea19cc3331a220ce22ebc6430bad26c642389b091b7236c68e49dd9352269c13849d992a62ff432d49d79a5218ac2db49d58ef6346a27cc4f91a49274e4a98d1e93a343dc1d049cf967e16da4e6cd2514821c0c21049cb834a272602b8666938f09c41678799108a270a069c0d304c903ee06180fa938b1c343c18b6493871df433249c19746258c5ca49bf90ea0a224dec103147a25a44c549bb9a5218b42c349b992c6202c14449b7842a26d6162824a936710a413844af895e12c413249b18dc625c24d6c48508b110a60838101108a10a24d5c1c10cb506fe0df86ca9313264c68f443393122634699436d86da1ab428188611eed01762198d250c1a348a02dc05b00ba092a2f1cd1900fe178a4d2d0e3134724dc87984d280cf2ed48a9406380c6019c125405f80be019412549a1803e006468e82e700d9219e40f886683f707ec184499f90b2215c138499d83e20a22219d0dd0866437a4cdc01f003a1ff468c4999994219624c6d09d0db2427a4c5c571129200024c4d09f213a0f7c69043e387be0f8c69946d987c634821cec6d9073914564ca8514930f346c0ef8d4b03b926163438dd90d11)))) (q (q (ReplayFast.packedGroup 6 0x2bae7ca8aea950702d461b49c3977634a2455c9dd115503d616c80f49317082c5cd498196b2346a4becb411a5123a668c8037025603e2422ca831a511f3e08a898a8213040c08446b78e4a1ada3cec20911d118565248b9685b7185416d4569965a270a16ac56905a902ce42287ce805b02cc016429d82d20a72296ca0f0a591c7e42b8b2d0f3a1c7a0adc15702b50d3e0ab834e8c7326044be40cb8332032a1aec63906b91e262318788987714146064a8187f22a02329c2210ca530e668e88590e0a24242394c378592194a61ac6a50e9930ce3ce895c9787086c03c8246812301e4048425d84ba09423fecf071e0a2f0c3fe4c2f82ae3062616c3f908c61f324aecd1d0e0e2572614ca5f039216323c8c79105121c3419481c914bd1e465d2879114bd30962e885b694970634525418f831e062c132493992720d7222ac37108ce11546d68a96948f3f8c30449819302291a1f3c3e70a45307e86690d28c83102438686410511306e14485ab800a148a19bc3f9066d0d9e2d5836698332ff44a98b628cdf19bc702865e982f174425785b685770b0c15d4c11894a0d6a5a5cb0d169524f666187e1081224f241ec5d11079303e18e8678981b29fc1188270981312bc2df4c078a0617f22a1c3710a852c9608a8b2498070b9c11082b08c731804280863898031aac4064bf794e2091a5f9c9a70f79279e66189691676279a5f6c703093519064b189510c812f9668e8cc30e0e24543cf88da90c321845754af7a14a2bda329c9830ca52b1e68d82c9032a2b1a5e6c73113b92c2e3e98b0a93032f347f1477388ce0eba34bc5030d2e3e2a2b1c9a9134e2602065c0cb0ee50b6e2b185c905b51c0617682bc85b711ac16d82c68dcb1c043724be18df61dbc1444bd7854e035a5e6c60f1f892f265fe8b2714dd1a5e7b286971a352ed65da835c978b2ff45364bc3800a1d6a097c12f03be055c5b142b393060aca38dc71b0b192efe69482210c5a203a5dec3a122910afe15f82bc977712bc5524bb596de18e24e1c8451385166e257859a87fb41e468f8d21211a18441fe4bb186e234825d7c97d0a023f8a562cd1b007a2b12461c38911851a5e28180c50d2e3e225d6cffb06f111968a88ba722a50b5630a846505a92eae0f9897684f7347c01e8b1e82d709ec0b54ba99f262baa5cecbeb1c2e2f9a091c3cd02452e6e0a481708b5f16bc7c54b978dc6211a5c8d0a315ed2e2e01e8966970f0cbc38643e787ce286a5c1c5bb0a05231610c821b04c9211e42388c496ff2fb46f48bf091af2ff459388d71bd22fb25bac5031f712dbe28185fe8b23420484842cf859e16425b2d0a315ee430256ac95314f9261e68d82c3031a261a55ccab9000a25b24becfb912f90d961b28d1a92fb3f0c4be8fcd15a92d7e7fb8366948b140c7dc8fcc93c32d7c68f48d7964e235a1d5cd1f06e2278447e83aa85ab0b5452245a38b461c325afc3ad1a960eaa2d8c5b106b926fe42d89be96030b0c10a8b0096b745445d3915296b3206c3c0866293871e744e14b3792a62ff459b47758eea1e445344b53994e1e2a0fdc1fb0cc52d4637e8420805b00cc0164b4f8066199a5a6c2d708fa291232ac0b5058a19525a5caef13262ba20d4c46717fa329c3c4861d0dc629fc0d44b4984e22d1e38186e4968b184483b4b4388d60b1a5a0c5ed1673171c3494b378f062db21fec63b07f908c64a28940845b08c411681ca966b1a4432e4b2f8d6a1f9a594c845108e09c2592c10d1a4a102437e84ec964712943284b21955e1f0a58fcd1f08ce0e9258ec95116d913ae22884eb13e12c6e0a6866c962f1e643324b159a361efc5ff89ec9627129458684568c93193414486a50c912c464b184fc961f254c2c449199a4a2abc48c4b0b99ee24244774b09964e1b9a583c2890e1a079c2c648b79eee22da581c08704951f3e3e78799147d2c0617685e8916f24ec45b451b8a3609c257dc2dd0579240610c8900916f140c45b80c480132c64004427d84fe09f2550c95115412be6414883105112ae67ec82991fb52ade5868ae89203052433647ab827e05dc40842459a520fe43d5424384860912303c707198619e225ac6070969170e69485c30bda1a4a1b6c5c30b9234ca062cab7018a0db218cc0c5156e0c6236acab7018a24021fec3fd0da916ae0628ab70b551b061fe86c089ab0ff426a42f3818a0bca300c0c5156e18021dcc0c5156e0ee249dc0c5127516c60628ab70b6124e60628ab712711ab60628ab70d590c0e06283028a072adc281438f956e03141c7461b956e186a005cab700163eb47e04479957211e225acab909692bde1fe90b495e72adc7d54aeb956e3ea2571c3fd216d16fe69485bf1b1616da4f7c90f0d5627ba570c79503ea297a56dc795174a297a3f0c89f0fc11dce01a802c8297052c336473f82ca19b2064c0c9089909de68f84670ee509ce2808fc282d734740b58d1d050209cc39f827695b31a944188a5495ab3f947d785fe95a72ffc3e48be89597283c0ec4ac9852a34ca347c6a10d1d18263048366958f346c01e8ac68747367c1d14ac79a36052c562c56501992b0e48588430e292b061db873a957b1a54144499592a6265255ccd25233e33148d043fda15e0ff48578d25148642c21fecd2307fa42c2302cfd30c0925664ac8d20853b347c18a81791c0a) (q (ReplayFast.packedGroup 6 0xfe4201840714b60cec2a28345164e15bc06484a502c208643bf840d08a2015c384846b02fe13020b0c333011a0e1c3148659013a100c1fc833b0b02347c60a8407164e03242528d25160a2c641a2856f0e3e242c0b083870c5216042038a5b0a8a030c653855d1a3e305459380c9094a3494661871f0e0e1144328846b0bbe30ec39088590d3e1e9c0e98a750ada13f405288c882c32d8c4a6897b18162e8451480c302c1025e1e28457094a120c242847f0cf2258c4b489f7110e10543a78c7b012e31e41a383ef0d2204e4311865b14c2299419c834306ae1d7c36c83330b8e1734096876316fa1c3418485fa8ec72c9c4a6475f8b7e16dc10b84428c6715745b1444383a21a1c1cfc72f05110c261518308868f3494383888719861a34221870d0f022d842ae83950b7e085c4ba417f814a15b20b0c7c91a3e305419984510ca218cc1cf85df13222f8c0bf89f711dd03266928cc30e3e1c1c4858679084e0c844fb89f501ed027668f8c15070e18a46928cc30e3e1c1c4858333167e024c25f877f185a0cec1a38161013a115c06487cd094a11b433c896913ee105407b83ef0d2219a609c865a81ef3494383888719861a3407b409d897e2cfc60a83870c523494661871f0e0e242c2d6859d080e296c2068669140e25ec0758a9708a212942138a1d13ee221a04bc097013a0c12334c28b1a4a330c3838ca701d611442528421084e29d413889f7133e1e9a32cc79d1a3903b651e8d1f182a2d8c4a6877b07de27dc348865b0cbe04e43af40eb80ae1c2433380eb01da31f22eecb271a3e305453e897b18162e842cf81cb04722aa42f38be31452196202dc07f00b50c2604e86d907ca148c69982f504ea0b44184450f93ee221c381874304e229fc17d43998c52024c25f8c6c811b349451d808d1472347a07bc70d14b2110a046c50f095212fc049877f167e18a41c3872b0666160423384ad0a6a103410d80790cd230f422c830b094a349451d808d1216330c63d874f110e19e42218c79054e0e641db812901ed02361c3862908ce1164692821b00f219a41858a3b09da2aa45558aad164a30f4252828d0e56160468e808d1906240c48987630ef61e0414485dd14d62ba44a088d91825320e6928c7b110e1c34204894d054e1da41db84131905304e17d827094d71dec4ee45dd95e229ac2ee47638ec6304c3b18ca116c5320e63c8678990307940fa86848a1f1cac6928b0d19021c1c4858c7b147618a41c383330b022c946618679042a2ffc5938321077e27d421f8887072a143a640c79d1a3931fe381863e8bbb129c4a645159a3e383452480fd0a2a17725c3cb9f17422e1a63ec07102b6091a0e9c2d303a6091a63dc6b500b21d2263bc20f09f6098463b4c7986420c1263bc5d109ba09225a6c097013a14ba0c8c5570321154e2a98b4c98eb175c3278ba8861307e41844415921610b205ac62b016a10520b7c1a3043205bc58d4c7385a20942637c28118dd032624280c898e3045408c8781133a2d82637c153049112b602b84ac835718a42548d990a8a06ac0d1832718d910560d382ed126d0e7e1998415073e08e214fcd1d0e0e242c3898295053e24dc177886a98db1dfc20745478a9a151c26e8a1b0491143e4f1870d0a1d31ae3178d2898d33f8c1bc4c67915a288414c4c339a3a330c6194c6583d216323c1c1110f06310a631c4a50cf103ce01e846701e51c4e3898d1c98c3429c3604b59953e183c5ac41dd9a36154468d82c303b92e2e5c58d1a967b089c59e4c5f93a6196a62ecd1b05a6252a34bcd1d0f3e2004301c6030d16061434b41dd82aa077241dc83b123e16ba62dc6ab07dd316606b82a3142d315e2e882150b6d2d0e383864a8b2729fc2c948b585a622d234bcb9910ea1ed414445e18bc22d0a1c2cef10d2d0d8e1c283629697264c67b8bea947333dc3958b4a90ff15742df47b79a3a242442187b68f13329c3c4861d10fe28e2590cca716411dce2ab803d0ee52c863748b2098ab162c43287c2847320d411c81ca98a7438c0694c51842a1c0605a87009817302c5cf8b6a85770b9415d49ad816e26b2600c90f1801313e4289094989b06e424d4bd797ae285a3dbcd1d0f26227c3db47c5955e1f1252eca5d0d091fee0cd86b886c324243e886ab06c11d9e3b387fa9897373c2624c4984e21c64623c77d16c508ae11582c9057931164a4894084ef347c1bd82769887210c3f08880872b15742db436b86d60e523dbc4c51b9e1eda620c1f116c1123e783875b1e0909161228db5091d30fe6da85b6987b0dc44d64701859206343804c37860616ea159d0a715e50346201840501a20aca5ddc40d082d123e1fc848e975f00f423380f097371754042824a96733c1c0968f048bd717ac59c478f9666215c3bb878f14d12c060c68b00972f3ebc7db85fd175d25de25185d112ed2d667d783b9153e09cc49c4b41955e19ea59ec139133d0fb62f585c70b710f9e50d83ed07cd0a4e149829111f92b267ec8fdb0b4e2b22571c3b7078d16be2d78f888ad715ac8aa498b832a262a4f7c6a510211dd608180ff13dd1ca659e884b0ee91ae610a872887030044007838086471ae4191431b86360c8a35dc6b90d7511e618d86ba870b11e41c2436b88f20daa360cae30d812bce57190c486ab0d5457940b981722bca1bccffd06f1) (ReplayFast.packedGroup 6 0x58468c416f82ae05020b0c38718d605bc3d48d250b02347c60280070f9217440bf840314b610145f18bdb11a205842c0838714b615142018c050f92082c107843d12fa17cc206877f04620a2c22e834310d60b440d141619a3a0a6c2528cc3046207ec10a8161133e1a443a082fb09320e620b0cd1d19861c1c48580c312ba074461987a102c2074a14dc38718d633ac5ed8cdf0ba21ea46928d1f180a1f2468e890b0e0e08542dc84130c962ab414c849903a21a4442b8859181907ee4718c3313ed074e58d826482c3347c14580570cce30ec1e181c10e1605820d1c581070e296c2a2854d040a100c2e887a90416083c21e897d0be610343bf80570cce11740e08a1b05ea21ac1f6831701be07ea0bfcd251a3e0e1c63581ab08ae0f142df85b7094a104c68e821712ba242c38381d1072e074c32587210e4a23344a2840904e207243f5416f9a3205bc3ce8d1c82df2f6c5f18d1f12a634940038941000e05bc6928707070e31ac2c08bdb17c60fe468f8953180a330c38f80c9012e12940bf80c30ca105fe14d8d2482df347c4a98d25070e31ac60280070356115c1e284a508261a340b78d1f12a63494635890b0e0e1c7c1cf834682df34742df855d0baa2f8c5ed8ceb0f7a2d8c0b185dd0ef6240c2874007800e101c0b741638e1a2da45508496800f34645ed8c6b080e0e1c0b1817f08ce115c23f8d1d0b7e0f142fa85cd0aba17cc107897d1a4a104c5208a3d009e0104003830b15220a4413e87a117a628da003cc6b070e119c227872d08ae11fc25284ad08aa16045ff87c9009e07e414781a3028209c42a2815717c6337c675853d16d20bec003870d0d56129c3ac8750852323f429e83ac808331ac1c38467089e1cb425685bf078a15741078d2508261f240278953008225340ab877b028209c40fc86fd0e1a2f8c17d417f870e31ac0bf8485019e2a520bfcd2502c6101c5208a3d009e05fc68c41f988ae103c2528c0f0efd05fe692870718d60f14209838708ce12b422b844f094a1cb405e8679082a0c74132828f0d5609c20b1cbdb1a3e254c2038c6b1a4a290451e838709ba101c6358163035634620b1cd250e0e242c68f8953080e31ac1e28413147a16041c38bff009e05fc10b899f11c616dc1ca86910b8e1734020894d12f6055c0b184a508ae34620b1c679110e1d2463d8321063a08cc59e84950d5e0a2432d862307b60f941ef86d9090634641518afd04ea2e9c699844f052207e40b1877e82ff3494383890b1a3e254c2098a41147a16041c38c6b17fe101c0278d1908ae129433c8321063a025c38f89f704e205fc243828b0d22226c09c88c50c462dec32d83950f0d137668e85bf0aba01044a6877b181627dc1388d1903562e8468f89531a4a31ac5ff87c908ae12945f185df19d60bec2cf870d12061bf43ab874e82c7058c0c444c1982a281a25bc9dd1611016e291805b04e9082e1058a9284cf1d446e8874a84c3099c130824885c7069c318854484fb0b8c13e44438642125214ccaa908121a5414c43ed9a66286c168824a809f013c694439f884e27da14dc29b02ea177c43b851a87331024357832109f90e5e252848512e90d5e2f384fc86a7129421043458e6226c21a1c407168e0cfc147840d0efe015c365433f87de2d2214dc7ff1a3d0a5e14d829704e90cee25985ea81d7296c2028407097e16b42ce85350f1203aa14cc5170acd086e34286891bde3472033c06722a1010e0e0804280e7086c039429580fe03e20d5c3870fc905be2e884a90c5208542db40978f022e945b3408d8e0e10244b18cc3154d013e68c8581011a0e1c3148d25012e12a42e881ab0f52347c19d84050806101c52d8545180a1f2426e8345012e1604254808d0c520e1c19d8a5b0a8a13742028403080e06ac68f8d25009e1c3c63b828b0dca10a461d404f8b0202341c386291a4a025c2e881ab1a3e0cec52d84a90806151426e890b042a330c3838c05080e0fe402784a90ba216e42c08629070e296c2a2854d040a100c0b7850b07da17c4206877f00ae11745478d33094a0a545c7863e809f08642528b4d067e0d0c1a98341151e013c02b840d16361e8434288db05310d1668e820f152613ec38785f30efe0a2c02b866708ba07042a388f5168e19743bc8c3a85330a6412442199a4a330c383890b0c7e0c844fa834510ae210c10c824910ba1e5c4568684868b34943838cc30c7e242c0e88c330432287214ac68511b60a54124433d8906114219dc0970ba212a431482150b6d0ce62ef857086131e046408b608433347c34a87e3110e188c10f89f683a7192c68f8d2512ea074439684090f9a1a543f1846d0cbd05fe51e8d1f0e0e242c1f789f70d22105463d872f02720c140b0c52b0c4502765b1894d0ef608cc4fb8887073d025e32c808d070e18a41998581012e154c256839917fe02741fc8403080e296c206854504322c9c1cb80c90a5e2d3419e834306a60d0428584b70d26055c319409d97fe11542338d2519861c7c383890b0666115c3e684a5090611fc3968679110e10543a78c7b068e258c63c83ef07a204e404e8217041e110a04ecb270b6e0e542e3894d1a662e7c5d08b710e1a001c37387591531025e32c808d070e18a46928cc30e3e1c1c48583330b02347c60a809d012e023432c809d1a3e30541c386290b02))) (q (ReplayFast.packedGroup 6 0xf06561818d1a350d9e6928b0d16850806100864f1a350d5e45a8d1a863b0b14104890485bf2bc44cc4273951a190c7bf8ba90b76140c5cb8faf07720d9c1398608853f155c45f421992621952084ca7f021209c2105c695124d069e4e287fc800f0e1c00341a38ff22894189404f823a0fec027834d078105be03c80f8800f001c694414d8a9a186416b85e080af055449f4007800e3462027c3e510d9001e027858108560a7c21581a7000e085c02784a90b0218a43e48405080634943d485450ab2153c68f805711ea210c425884d1a3a125c145869104ca05bc32e4057809e160425481a70c5215142a68559040a10ac20187c9000e085c2e8805704161dfc22e81a3087a170c6a885f307d9015e02785d10b0212a40d386290a8a153c68f85590f5234942158403080a1f242038007042e3474485885f10b216e453f83410932053435a80570e820c74132414d88860b7c68e83571a3a013c25485d1000e085c42c8581034e18a42a2854f10be15642158403080a101c2528d1d1a3e349424b8219051605321abc8f311f2126402784a90ba2001c10b85b9068221642c081a70c5215142a78d1f10be29fc2ac8d250856100c20287c9080e12ac58c8357133e0c744a282650efe015c3338651135512ae6928707121631ec31f8321151d0b7e061893708ba0b7c177886b01520c5c59a84968887349438385810786129463d84430c7d0d5e68f8d250d221d043578623064228bc1ab414d829a099224cc04f0952001c42c8581034e18a42a2854f1a3e217c692842b080e1c9461d449787de30ea215c04f0ba2001c10b84a90c5216da209ca3b156d0d662158424863b0a3c61d4007800e18a402784a90b02069c18e8d24853f18a42548a5b063a3492003cd190b02013c2548629034e15143e4800706b20a7c47a8ac30e2a1bdc0618d1d05d6117429282c10b861254435429f8f3a104c2038359042a18a402782c51a4a160425481a70a8a153c68f8d1d1866030c3838cc308ba25743d08b1b081a0a7c145861f0d3e30ea24ac4830be61892209c2150c52013c2e884a90b6d0d6602781a70e4a18a41ac87211a4a160425485450a9e347c61d879d18650d662e88d25095218a420383ef0b7e30ca1a0c4131a490c7651d85451472259217dc72b15850a4e3f58162809f013c694424392a22a72111cd1905a62eba0fccbff164e0f6a0fac4d50d85013e0278d1882bf15740b141418c26154a07bc77b165a2d8a076c467081a26b2075c3cd07a60a4a064c39b10a9013e692804f0b022ffc5868a3b164e03243ce8d1c809f05040768b2701d6013c314845517fe119c07b84a5018611420a0c79d1a3903b659380eb009e16043148bff08ce1cb422884a501921e7468e40eb809e18a42038a7a809f34640278d28813b148c1ee8a1a809f18a4027409983ea312c3da404f9a3e013c6928a3b1471013e6948d1f182a160402784b3097a12fc3bf809d090a06ac54b80eb02be0d644fa895901320d0204ec04f097a12fc3bf8b3f0b0202743ce8d1c813b347c4a98c15012e349438f809d080e1034064828b094a30ec42c8494813b349468f8c1508ae1f34252846d03f20322027c0b5009e1e7468e404f842a2c9c4858d251a3e30544a9804f0b02027468f8953182a025c6928cc30e3e1f2420380c9094a125442c8a7f181a1c9417d874100821abc1908242813b115c1ca809d094a2d8c13e80c902ae0c74076814115fa125a04ec953182a025c4858d250e0e330c22b8395094a253413e80c916f6088c04e8684892f1dfc2274495921634943838cc31a3e030c32885df18761c8435180410d2a0a7432f81590ea50f7e47a87850cc10f6e3c08ba50b190eb660d8316852f0b7c3ee4293852e0a4a1cfc6e9188503de48580f687330c8429743978a2a08e21a3cb2b18890d0e40f8662800f001c69442f594521a0a14dc7af1a3d001e67b800685332ab414c427d8c0e3492121cd2519862462003c0071a310106692840916220a22003c007097e12f4635877f04860104003425b994e1302121c387095a103a0fdcb05094d07e651e8d1f12a63054485871f0e0e0fbc4fb81270cd21052020c4a91a3e254c60a84bd097e1dfc59f838718d616045f185410082101c20680570cce070432d8651094a03243ce8d1c8083349425484b317c61ef46758bd319be1f2459f8d1f182a254c04b84bd097e1dfc1c38c6b0356115c3e684a508da1ec42ef8671081201041f787910ef630a438f86fd1832096c68e8769082619e45bd866511aa238c3a787570485001e0038d1882c334744cf895c8083349421089cd0dfa09c43868c28800f1e740208a5b02c212b42c08c6b080a0e1c2558bdb178e119c00381f9094a030c22841f9819234720bfc145069a09d2020c161095a34941c38c6b009e0f1420980410ba21bc42df81d303f101061c38c6b17fe115c25280071a4a0f14209868d02c2119c227872d095a06443e4804f17c62f6c0bf820f072a1ef40b182fb03f60e1c635816108aa16045ed800717fe115c25283c502fe03243e48467089e1cb45f1820f072a3494209868d02c60bec3de897d090611fc2a9804f1182231c443830b0e060104138829109ee1e8413e41fb8fd6055c3bd814104e21c0c0fc41d38e0e34720bfc581070e31ac5ff8457094a001c0648d1c82c3) (q (ReplayFast.packedGroup 6 0x17fa31fc7d319ee27ea183c63f060d26262b287c91a3525662e884a30d251af635e908d212919ae4ac866a930f2a342dd49859efe2ea2483c4851a41143e68f8d19007a11d428780548913241c24447919a46072c234879090371d444f1881b080125fe16e82e91a6525ee59586a892ef1134252827c92eb348c51d81ca824f040c48a88ab161a049a4a1c9150e0e0d02000c95b128600024b2cfd11fcd25665d98bb71a690e8e5fe83a2885b24542164955964e30ac5cc494593a62daa4a0c17b103123061c388c0927f3ebc28085b0927b18542b489dc88df2ffc23749398e1a2e1c61a4935964e1c34144894f14f923965a882889137030c68c453b989a13b21d1c56f141e0e8c68f451185fe33dc5938bff0f0a2b4c53789bd16d227745b98a79147d108e28884228247283c2ab8a6e8037347c29d85570036048c13a408f811e347221bc707161a10da3f0c2890fc21bfc44d44b7985612da0e8cd1d12161c1c0e847978f2e2e945938b9487470e8c47249198f2a3002489ca5318fd241669485f50991240e5dd8d28860b0edc1a683048043008400e8d1b029e07bc4c348f98496093c2ae8c2e91830e2c1b888c091e71bf438648e5941e15bc1d248db98422fd453748d996d6375c5b348d58f0a1fd2304c99317fa0c4a300c6010a0218222b4c7d90ad1002665e8913184e0022466cc2b15b5132e26584d1048d232668d8155158921ae602886a918f283c2a78bee918b1d44349473f94861d5a0a3c1470e7d230646b8d1e83db079c0f6888090cb060c3a6817905111ee63dc8b168e5f1e143a140359a36347c01a872f00aa07622c5c58b10ca1622333c6671a35131600f80211a420dcc1db834d0af628621a0c4c506821a1245bc751101d22d6593897e8cef258c55986768aff1a9440f8400892b0ba42bf84949163346c55e8228842f085c110878c8cff1ba433f486d967608c2435c993107112b6694875119861a4c1108d1c817f02fc01984ac90bf083c12448398f9233dc18943e99a4a1c1c66183e88bb7217c2ed883913520c4a42fcb3b134e2fc241cc5db0a0a29ba3ffc707161a242c395874e8b7b08542de433d86e20cf23f4c451094a09f2163c2cd058d13ce0cc84f28453346c3df88670fd1052e114814a8fcb3464694862b0e56146c6904071810a01c23eec37b14f51ef63968d290c56292c69488e50e5a3474692872b0e4a1c846198d191a4209c44b4862b070e146c691827d094a114423384971a3d1ed625f840c8f5f347c5778c5e8f2319d404380f0883b294420e47899856193224ec9830939064600381911a35074e17582e503a61d223c3c0b710a91e0e1b88d20824f1c1c09344998c520e1c24c47739a5230fc2c3476d8fa613023b1c7bf09811d0e68d87430cb91d7e161893489f71d4466184fb1a391d660038d1a89330fe424c4633951a18ca36ac6d5018a346a3abcc251a511d466628d24830f06f40c386848e9727c419983a48e5f346c01a81668e3f045c08a848e8e1f09c435587708c0f0404303435586aa3e2405c830f1eca3d8c6bf8f8a836706740d945fb9a3a331c2fd43499a3200fc1a442938526346a148c37305210e5e1cb8d2285330a6468d41a98352348a027c04f1a411ab649e8d248a2b040428a40ed86e203b225bccf7096d159e2b38d18871f1ab41c744ad802212b21f8c6ad07e10ce670b83388e13305c69446f198e2346a375c1190f0503466d680d08dcf329c59b46e59656149226ec19b09b902660f2809886770cec69440f381e634620c8c37303211b765d78d18848b091469446d986f61dca2f5c5eb1a511b2e5908d22846328f41184225932a348a0b8c4bb044a05c2264cd29099216d2357c9851a391a2e68e8c4b0d150d461c48350841b22c46334091841a024234fc9771a511a265208b4681630f940584307860e4372341cc7510c119a6010801d0401199e01e86ea812b30743b6406b807e03c2013c095004e01aa332c96312a9198610a8c1681a7034c87190e50c1a42f436b4341842e0d042da46598186346231fc2a703ad18e664d8ca11a6918ce45b85448a5b14b41e4462582ae0524220461997fe058a309cd21071606444c446078f3614545aa8b988bc312a43d4441b8666106a183d0df00ba0c1a2eec117022630ac4d0457d8d561c942be407b9a46118c03d841a8b5b28ec51c424d841e286c12643579a360b4c0aa83571aee0752189c31317d515be5ff8bfd1a3600f468f456d9a36155c5c545678efe249413245599a361eec4f645539a3a1fe442187128a9b1f2441c45479752193c43045459eee346c7b1864f170514be16285d5042a2792038c2150baa01c21ccc64b07321432260cb27098114ae1a085b48a4b251c4a0451b818630b21f8c38f16bd0fa6586842687cf00e4291403b85020a0c1f383e907e209d200dcd1f0aae006400d803a87af0f5c50d4517810e01c228ac79b0ecd0c4e70d8be88347068c51183128a1f346423a876a89bb1f5c260cc2b14dd12b649989c889573edc4978fd31081114e2528b0d08a511a657e8468871f2a343218f7f17523ee41c7863904e5126623189ac88db34a42e884a30b6d110e5bc9140887b3f1449c405780f2015a17acd1b09021eec17a8a2914610bd668d87bb09020bd2215cb3f094630621f6cd2314921b721f2c46d1a31) (ReplayFast.packedGroup 6 0x254c57786708cd73f0c5b746439a3a3f1428086219f9a31a2181c30317522bac5068c368c3702fc7bf8aeb1342181e7b28c368197186c065410b8216181a179c0bf05e5187e8548af28c2b42a4360460f90a21af2300c851212d134e26986bc8bff134c84b43799fca0de22fecfe516bd0d561aa8fba8bd30d547de400b86aa002a05cc0b91f75175e05c8fbc8b7702e400545a78daa17f22bbc6d50bfd151e36a8fb88a8b2a342eb4521951a190a181c3030bad1456080810b020e30ac16742918522347a0d4c4630351068660a81a08003000413845038c3e23e21c7c38f0c0111e644f86ac88e318b44f24437928e27e21e1c9f70e1d0ece0858514870b2964691401f86e228e200ec01d003d0dd64ac8d28868f10dc692431b8cee349218ccca312bd052e258814a83a70bb40e94083810634a217dcd25161a244a004cceb00110b9e4c8886c8133026468e42bb947a0d1a115cd251556256c27c41a18f0a1c344a98ca716d906364c78a4f0dc905c668d88f50e5d032e35880ca82430b244d840cb93320c6a05fc3030c8500864998754802f005c18780b90016048400b8d210196008405f8d2882433ebc7dd86b10d7612ac5468682821f34747e2850112c902fe1b8846711360c3c05c80bf08aa18b47788451185a103c6928303094a348c147868302423ef435d8605125e0aec7dc8707058a03142a2857d032a052419f817113cd03160d087548043032c00b830f017200846908017061e02e405f82c5018a005c18780b900160634065810f024a346a0c6cfaf1f761ac435d84ab151a1a0a062cd1d1f8a063417382090a021aec7f38fd11f7a08ac69440219de20c0c34181211f7a1aec2558605125e3ebc7dc82bb1a52226c4218ef106061cac67b812516161f4c68d8ee10a4221ec478886f11ee03141c28d230eca16ec30a8f770042292c3fe862b0ac62e743c98c31100e19aa15dcd1d1f86183c4b2422b8c5a17a40768195034226aa0f1c707198628d2092ccf705f5043e6948d21002e0c3c05c821508ce0dc431689ad080a100c5418fc314ca1aec2818a8d0d05032e00b830f01723fbc23c8121151a1a0a00bcd2106e23d9469080bf024a190c05c800b0196005c4d08fbd0d621aec49784ab1f5e226c694810f10863d9447a872b1615043e22a84670c5a34942078451185a1c1c14784a51a4615f4087833e831b3f1468e800b0a021aca090c00b1f7a1ac2087c9690fd1005e7b1818d1a42032c44d81250c8602e4164803d017e34a418c8d1d1f86299435d8503002e34a432180b91eca151c15d8faf1f763f447f383b31a42271448f83b70b4e226c7b1803d1dc21ff41798ef100b231443108617021e348402c89c5123e0edc2388ac90aee12141e1410f90aa043c1ba8120802f119c316840f08ba0cf469280170456078c33d8fbb1fa23f9c16a896b0abe2b2233dcbe51f5d140e7de8fd110810dd62bb83c286331c447b142bb91ea210c3958b0a8197049432180b900163d8c7b28fef08f229943588fbd1342063415d40bf817e2a3432140bf801a0dd450c8479017e3ddc7f786bb01962184060846700660a2c7bf8a631186012c7788a8d0d6a243c2a38fbd095624bc3028faf10863ee44918a010632348c783871f0b5e140c2dd8f650f7621c453382c908ce03cc3ad876110861c8439a8737145e113c69284091486141433d895b0ef1299e5148c6b0ba5298e1ba8a8d14c528be3168d28945311442438d24943321840058375001a1ac47de8a29145e28a4430800b0d623ef41a889a1143128be68d80bf134128a6546864290c302e41aa830f145e3dda065c375151a218454686430172002c1ba8a63001a3fbc05f804b01963ddc35a8f7f0e56151c7de86b10d7624bc5148d2490c311e432180b9001600343588fbd10c202fc4d04a659f86347400586b30d62183c7d78fba94c7190c05c800b001a3d8c3418fbd0d621aec30280bf0a8a3ee250dc371070e21ac68f49bf8be6286a21eca6314ce177a1dcc3b908791d9678387651e0910be217879b102a050c4df4a61924e04f420047a9841e31ba1bdc46706f611423acc7a90eb110f65ac843c94b704540868a1c8347309c0d1466f8cde347a31ecbf90c7917e60038d2286bf17e41af4a59994e2c3a27fcd25147a13fa13bc33312a609da529c03f007a19724bdcca712f524164828d2894a3347445687930e0e1a1251fcd29042a16e23dcc6ab121e1eca37dcd1d1086242c37d47878f0e34620f8c1e703e2163211cc1eb04711de613887790f71086631582188c772bdc846863a9473119c4d6448d891a28c62c2835e945f0d447b14a29961a10b2512cd1900f2088a2cccb270b3128665468860940f330c53b49478ef625344a38270924734640428475058a248a29cc2d30a7127d644586a510311d0e60a83da8207346c08180ff182a1a443a149f185b223d415b44c98ea213224f2c485019e0fe422c463586d618d41b148ad915a0a1c68e49e3880e16da482c4b312091d1e8468d210d7a1afc5a284d285532c1415447458e8a1d1c406407780ee07521ecc3d907ad276635a84a5077d274e4ec8d1e9393119c1b88a96914b1f544d488a49363066c15a49ab9a3626867bb864f130926662558bac932b136c2728b1e88730f943e640838b0e36dc21c401f8032007c04146338c66))))) (q (q (q (ReplayFast.packedGroup 6 0x12a42538bfd0a7d15161e68b528a7f312409c89da8a5b001c68d81910c262ff43d7452591361bb2291c60716dd060668e88430dfe22840c044eb9a3a210c485834717c1106e68c8d231a4218fc28d40978dbe1c8c14480870836025a272c8f50f922352168c15905a1137e631845683472dfc0d1867085cb0b94164889b04420af2085c10b1545136631d90c089af3474661876e85b333dc59382d90c11129e4c78a4f0a490b6609b82d886a7101c1a9449f91c2239c5f3445f866606f2211cb270c310cde1b8862d11360cda1fbcd1b100a232a1f3cb3b14f10f3e5ba8642879b0e1c31485e087671c343c588d90aba106a1d5cd290b9e3022171cc4f05c5084e83f8212874b0374207437f96ea301a1b7cfb70c410d5e34484968427180410940fd994e292407e8571188d0cc65d58d28865b0fe422f8c3c862334747e2850117690b8e15988df0c3d0b0e28089a285531a541884295947613ba105cd1b182a27b4433820b0511098e68c811d0529077e2bf8040837b02141b741b194fe274a0c7c7d917d1062e83f85fe8217242467b8d2919be33ac63589e718561e7c661818f0316078c0ef8b270c0621d45708885051206f40cb88a903622e6446084a7160a346413184210e9e101c396872113ee1fb421c876702162d5c2c44263890a02dc5408a97152a07de1f2852883bf31ac6758cf71a3e063c0f18cc30f3e30ac4848d2919be1f4c08881df1a3207dc6168d230d4a2064108817302ee20bc21d82c31732098c69a859f05510b0e5ec8bc10c4507de484872d016e1c1c352875302ee20620efc1591281062e4f38d1f1a520a2c68c82e3081a265c07f81010f3e30ac48487d30eea0f0c355803f0d22206468d81f7058605240c581de85c734646158cf718d61c9435582e280b31ad402c418f93ce33dc63588e3133e0cb44f3899f0516216468f885714fe238c3cf8c2b121234a43e98405080610340c789e70d56267a0c7c819101a1d043b88d191a3600fc0fb818e865b346461586ab05c7242424384571181063e0c7814914050b66138897312d21c5a083c10702021c641d940db84e20bfc06d42d7a1020dfa168c13d0cad0a8e586872b0507242c4ff4281800e0d4468d427fa2a22ee48a94265942e347c3088d2081af035c690425181ca26847b242278c9e30dc5b7421b9eee186a109c61f211a4242104ca7103d610220f6c3870b020b8a0cfc90f0f7619220c2c1af005d05be68c82c502dd060634388090435059669180fd0a51051e0c08197043503962a28ba915d628344c340dd86e2348206cc55d0b0d01563e98055041e34a202ac1470182347c23380d906e206141d283311a46133c2748333132a03740728b270492329c69485b90ea217b42f98d2500aa2ffc3c28b6d1746059431689e282cb05940cf863719ee30ac22884a5121e07020cfcd1f08ce0dc41d283311a4626542748249194e0ccc3c28b2717fe2db45d18c2b1a46347c1b889950492329c06083cf08ce2ffc3c288f508de2db40a6847b05a209443c8807f155e0edc4ce81fd033e224a02acd1f08ce0dc406e8d1b05a60b6c12881d5031201fc0fe805483831a3432441659a46329c593835706a22ffc3c288f516da1fac5d2870d08121ba434141479a3e119c06c8371030a0e941988d23064e133c27484d90666265406e80e50a7e0924653814700f2094416b82d11a5206242dc414784ca051c47a8ac6828f09241e983cd00260594169825100fe0edc4c1814682cb2c9c68d8bff0f0a0f5c3f58b6d02ca168a0c4c5ed0be623f20c2c1850ba234a20c2cd1f038200f468d87c90d9215bc23380d906e2037407283d3079a06140ab81530cba0b6402d820f1a51061668f81c1007a346c3e486c908ce03641b880dd10be34a2072cd1f0bde0e9c49084e509d20c9c01e81c10a7e346c12487c90d91037668f828105060edc2f783a7065a0f9a06ccd1f08ce131c26d84e109be15842ad8b27030a0824124828504fe34a42dc85f3137e00ec6908371123a0eac23f80d90a46091c06e80e50311036668f8561007609fc142855b08ce0dc448e83ab08fe036429180df0313127c04d81890c5e33dc22e4189931214b20c2cd290442347c4c48b27098e06146538d23154a31ac61588c6830b131c26d81850b72349468f854f164e26242b28d1b17fe1d4436483d702e61e1426f8467031231ac6d68ad3026a29e41138969042613f45b68ba50812108a0c4c1851a3e153c4c485651a362ffc26384db0b721b241eb8751154a16fc691889b080e2ffc690837102e61e142338a6d109a212c593813513ba29e42288949094a2db45d2885c830b347c4c485650d92346c5ff83d702e623d4593855b0ac2137c27084d709b6131c3168d1f1a361e1452984670b722a942df85c30be6348c6928403080e329c0c281ed010e34841d5827f18e50616204873505461ba41fb88810816061421084a5159a34841b8873b09d60edc3bf8165904605940c4473585121c3458e472f929e2a72387cc07134617f4372c5010cd51b5620f802b12511b065768ae88d7b2dbc469857680df15b4037894a8d67349437e8b408d5b305440946839a46329c33a405980b220321efc7d1180105c668d8c1502e10f5e1ef8d1a813b02741f08522813b0f5c04e46478c8e219a33dc98716dd05c634881708cef) (ReplayFast.packedGroup 6 0x15aa168c1d105a101562de805485a306f41b542bb979a25c44ee42ada1a605c45b241038606234c081429383de45641b585b30379094e89a82528503438c1c9426587421b4212ec9610da1094e4b0914a8423435c874420fa1aa1b1a101d0d521d107ee2dd86b08017002c35841efa31a17620e8d18d055906f68c684b48347021c1b4418d85a2348a06dc50501b5049e0de8d22813b0f6404e40ff81fe04040934185871a06120a5c0e50b4d050e0ca814a815f18dc057413f85c63482072c0e50a8d04de0a183f0826b01cc03c825c822f2e345c784fc81030854236405580aa34a4388808082070bcc5d440ef98561f4c5f740bd864a0e8a04ac8fd017902066928d1d0ad202543448081071624f453f8d1f1a42030c08b40819a3a210c692870712161c4c44e88a304ca002434485691a520aec0778d2113ee0bfc31680810186121c081846706e2114467b84110825040e0778b271a3e2ff44a98be919be040a08bc4670ad234a4316890b1a4a02043f48a2912d227da081cd1f114622742cf81a2812b34742b480551a460254081899315ba27741648d1f108e00f406183ba8207348c04a838b1a520fe445940959a4634a431680c31a4a099469480811a3a34841fc8463185a114c04a812881df2c9c5fa8c1d16fd025605b8d2907f2118c68e856910862c9c61689ad026e33dc4608d1f012a309c0f7818d027e1f6c39982ff12e60a0457f86c0818307ac38e40bd8abe0e9a04bc4d50d8901ee383826680ab34941328d1b11ea1e145ff87c90d920f5c01f8d21164e02f467b883903de286c4de8a6f0c7a2b7457289a715ae196468f8c2714f2119c47789cb040601ec65380ef05b2179c68e805508420a4c37c851080f7346c5ff87c907ae23d45728cf711de080c694862d184e2b5c56e8b270f0a1fac69183f90dee01ec16f855d193a328c06c8d350ea20c6c04b89dd0e5229a41448b89104d02f6694862d05ca09945938d211a361f243648bff0f0a349469480810182329c5938d1b17fe1f241eb88f50f0a1fac6948cdf19d602f468f8455020633ac05e8d1b17fe23d43c287c90fd62c9c02a811682070f6c149858d08121bf41298ba110e619fc133821103f50306189846f026a309c05e80c1164e346c5ff87c911ea1e143f58055022d03062c6897b16e61bd419f40bd964e346c5ff8d290f9223d43c287eb022e083c65383d704b60b9c081895303421ab453c8aaf0dd2094c5d088810422167c3e283850fe2030405e4117994e1e1447a8d1d1086330c08b81d10e690b96694862d1a52348c28d8d2085bf348c68d8bff0f0a117c5b142d9994e2c9c68d8bff11ea1e143e487eb1366045c37186eb0e6909963ce826485a32abc37486cb070a290c21c427f8f1e09c2132cd1d10861e346924117822e0e7a094c72b0829019e033827f065e04a207ecd1f07da348c4a98ca715de2ff42b880fd047104fe670813e846b329c550870d0e35080619988b4828720dc41f814283df33dc30441d989b6131c2dc418f86ee00f42b28327163d04be565812e83033f6c4568fd882e30434088826482b319dc68f414394420802040c215010104fe57a8318827b056409e865e825345448a98067115e2ee443940ef99ee23dc5fd82de8103060468c80810e223472040cd1901de05c40408d210e223494661890b0ad2210c68f8371007a2c9c23386fb02521a8419f896901861fa2094c4d7194e347c5f0864112a2149c52b40ef83b2050c09e81291a36346407781d9028604f40948d1b027e34940c787fe81df03bc68e41d9830234940408a3b1a3207643958cf70782330c17284ea83b303bc68e418f8e0234620c0cd1b11ea1e145ff83f68103020469181711a3e0cdc6904081810204f40a181291a3206040778d1a830305c40408d251a32348c6908d1d1a3e04dc151412997fe1392092c6690ff902060408d1b11ea1e1468d8bff07ed02060408d191a4634840618c2c81df226c37640818102149468c40819a4a348c0b88d1f1a3a330c2b4884319ee2c9c68c803d0df6049458681d10e1a0a2400289630102283c2ab856501de04a209bc3f9003d04a646c8973046a281a077c1371379020668d872b19ee346423a83c1059207640f780810bee03bc09487fe82e334941688bfd1a320b9c0b88143027a139468d86a1068a29e43888c3282e334640c08d21031e0b4416c8137164e2ff409c8be919be040407f8593183a309c17381710e22347437d88431986242c38381d117c2154c511864086af0e2c32843458d420d5a05ec9c3017a30b216cc2e714f2254c6538b2717fa0d5c3be8a690e522db45b98b7716f6102439a84fd11821bf452184de831f0b440c08cf70c1204dc6928cf717fa2c9c4c9818f06ad0b463528d230302348468c82d11a3621ac28d42d19a460b44690851b1a310b46692818119ee182409b8b2713262ff40c78d211a46346416c89730e62118c426828d1a462c9c5fe87a70dbe0d441fc89c3010e0eca03dcd23154a173c4e184cf00f50a0668e8cc30e0a1fe435741819a32106c0c08d21000e1c4468d41819a4a106c69080071a3634744218953194e346466181810a8a056409e834505020e1c1e682d1167e12f425f87b514fa1dfc4bb8b7b12b90b464a9819117fa0b442b482e702720cfa1a2c953194e2bbc1a2852d167e)) (q (ReplayFast.packedGroup 6 0x269c4d48e091a3e0dc4308846720f2088402a8d1b1ec60c3c4d08f77068a3f148668d250f7e193c0618d23217a11c448284c30a3e17747789141225e123c20a8c371dc23fbc1e7838f06ba01741098863096a0ff410890d301a61b5c1c8825d1562074431a81bd05ca214c14081d7076215fa041cd1b1a4234740418d231a5206e456e822100aa030c592820081071d4469484951a3e0dc4233822101860fe404184c3099211642a0847f058203620dccd1f1a420dc42338d1d1a52346c06181b9185a29ec19e83a108a2348c20384050806129410e8d1b0f7e30ac2cc421d8442349402a87bf018624c422482c10afe21746ff86b3094e12a410282d0837334746908d291a3606e46918d251476088402a80c3164a080668d87bf164e2ffc3c28ca706320b742bf41b9985608040dc8adf164e0e120dcc0c31a3e119c1b88d2907f21164241847f08e2088402a8c2b1a4a1efc4228785120a020c5938bff070a33a467b8cdd0f4603643a885dd03720bac15b89f1059a294c23d420198561efc2cc40d985fe0364100829081db030c19a821d01d90b061608afa8823088420b43ff9476329c5ce836d9a461024568840b12ea1ba448642dd86da1faa165cc571a51090e1c38221059218c4061819b057a0ba416e83f9112e11fc04182ca82c7349434487bb121e15fc65387850c6210241ff840710ba108437e828904862e140b143ff9a4a1f3451d8b2510ba0a243a883ff0b690e8e43f80b109dd077e3dd890f03bd020e0418d2884231fdc208821085e721cc179406780ce0e8c457406b810e01aa1f9c915111a11121f3cd1b0592059c2878966870330ac67b872b0ba60f9c42688a50d56104c2ed433580a60e02113cd1b1ec6089a066cb271a3600f4164890f18561f4c0668b8b02ae2b641f9828915f20cd21f3c72b185633dc2e98415134e0f9a209c7df14a90f36144886714c10c6e23e85610c2e0c6a1e5c221079502f65938475130602f426e414b93460f340a589a287970b2401e83cb09390006000875a868f207c4f742e38f7e2454615879f198610a417183ed0afe271c5948973068e1f8214acc0505520a520a5c2c3088e052a14ac2951a450db617589f085a30db425641c1922a25e4209408d998628ec48a8b0d011a0702156cb5b05a1080e85d821310c642ec69187f704060ab428e40fd9a3e264c07e87d513f5127e61b82c286870d0c68d448b964e21f2223c71f0b5d10f637e853a87ef2c9c1fb43279fde0c9a17dcb8105f50d0e34a8342852b2bbc14a432793460854353832687db1efc615848685530aa468d43b185d610c20dccd25161a192437e84ed084e2ad40dc8abb0902126c40a879b11290c9e10d8f771a363d8c3278c37148904967788b6f024a10f215cc2b91015058e6158bff07be1c640b1400b86aa002a161c37f058619ac2fe40e593a22ef407242118fee0844306832681a7111c10890d301a5099687789d1076209920f8c1f10a25099613281ef06d606f40228bbd04a60fb48a04097a25e025c24543e787ce127a08cd1410231122e0df848a86ef30ac5938376896b0b5c26c44a7994e108a11acb270469128626884e70b6d122e3fb89d10231121e2d08dc30c990466897851f023111be5be84fc88bf07cc4c54415921e29e438a42b185d6243c15840e587620392193d0bd16c904de2b8813685cb4554172429386fe0de209bc99f08290466367832681cb1b4c149405d8a42040c2eb81fb01ca1aec5d684d303ea117c86e90df00ba084c55f8136811b044c08c808c88db004400a859a866f1614174833685cb456c28c41d1a2b20742022d15905c9010e022804288c344d436d41efa2c207ba107cc61041d117e26a820e88b7318436144558c2a1b0a072c0e50c09111e5c890c280d701ac68c439f873e3492000c56300010a7e3e1829e81b7267c06d410b8c56042a1ebc3d71a510cb6316832c85731f4c15c42ff85fe34a221ec6bd0c65063e0c78d1e885f28ec54a42d1a2b20b4220ac41504e1042e259810a87430dc422d83a086e71aac216429f8e9619d2128c81d1042191a081c10304a1042e1b9829e8167042c68f4001816615c4000441b8aa2128445f41758ea205d220ac79909ed06c60d88d1e882727bc204417598561a5a060c175018110460b881d687ef2e9437342cb8c5234cc29982ca810717142f68082857f25fc15f8d32859711841658a4c87e32c9c07743ed8d3e44ba108cc1f0421079e0f38c4087d325a40b043d9915a213a1ebc629095216fa1e6c99b02950f0668e8271133e1e643454081810234a2182cd21060a09d2085c50502150ece02481d487471bf424d43a188fe11421cfc85b085e0fbc0204393891634a2196c0cf06590e367bb838c859f1ad4167435f9f5e09447db8f771a363d944c3835e86f331a43728378871b346c7b1864f0cf50b663ca86cc85a30b64168438597fe111a1bbcbff0f7e2fba1b4c51f04b90206316808086bf3f0c7e68d1d134620ec38742518a4209421a2c5e9125d015602a8d28866f120c313835e865f347c602843c864f2ac4149d16105250c6e2e482c686331e145ff8734811b2c3451d808c86272ffc3b143078f7e2f1217fc6170b96161a179c32f05110b968b085b285c7349452783e885bf2cc435442d18a320b42073c0e708fe27f216ccb5b060e) (q (ReplayFast.packedGroup 6 0x33617b848c817b074402ec2e500b9022662990cd21a501ae3678ab103de011402ec1bd00ab0dac31b8362800300043168d28802b164425a8b4516c900066928be500ba34a40008403080a260c1fc8d231a4a101c0688055002a1f4c69082c90186088415e86891856022417380ed017a0334206806b04420fe46918405081a12bc0a1826907e901ae147806b1232125a035c055002a0344694800107f2348c02e80c30592349404480ed08120b9c344840709de1f0c1f2808700d622e4206828f01a503361c480c198560a2c167888e817b348c3658b52811334a4000801500ba0b2420184051306030c11082bd05d20b0406880550fa6348468f8467007a0dc404482db0e76159447e827b0b8612c425784cd017603041b2408980aa30ac694800107f2348c69280150fa62c9c2488ca7011224643e78949067d02262338d2106e2030c02a805d002a34a4000840707f2348c201840513060b243298d250d12124465380bd08a21294593803d011203443e980d908ce34841b880c300aa017400a8d290002101c1fc8d23080610144c182c91a4a1a242488ca7017a1144252803d011208842ab8163053e2abc06640d981b204342bf808d019a23b450780ee81b3348c6538d2510ba10246ff829f0d66283c11a40c183c21ad44ab40bd964e30ac3e98b25024612dc066408d8d4a02f43d940038d4a1fbc3f18002800334945f28d210186023469480c1177e03f4000844d09620e0c2ca80c1177e34a4110805d0592030c0aa8134800334a406080fd095201540618d210002348c694801501822efc2fa8221116e1f4c068808d0f9a119c68f848501b103f616580c081db0b9c3e986890d4a100428a817301a729fc1e140c19a42030c04687cd08ce347c21c80011a4600545938491194e0fdc5fe8953031a06a41f789970181023669280011a4602342d68014811b017469480ed05b6005469082c90186015468f818f08ce00f41b8856508b21cec692847f09060f445f28217177e17b406982bf0336260c1c08075011a05440fe81d481db30ac00a8cf70002348c3e98d2100ba0b2406180fd0c7e2c9c4608491194e119c01e801f02460224692827b14762fcc395868906660a7c13888ab0f9e10240b487b8800300543e98d291a42030c6168cf701da27ec00a80c31a4234a46168d1d108601741648d1f007a0cb407983bb1a4a1ffc07f87230f6e0002076cd29002a030c6908c2d19ee1f4c4fd8c2b002a030c6908d29185a33dc23187d300ba0b2468f803d06e2225c5938123075209ec1e883b5064a090c0258377077a06541f340d1921e005600a8be51a4902f63b080f2802b017469480151a4a02f469082c9018601541108c0309e6048439e8917056e03443d1880f05d61d442fa826b01da0c341d540ed81a603661738c2b164e2f141fb8bc90bba0e2c4cb818d089a304414440d385b6347c233803d06e2062439d4015802a2f946924015817a329c6928d291a42017416480c30442300c27981210e7a245c15b80d105d6034c0618d2904421cf402e81211a4230b400a89931789034e069895317fa03b43e68bc507ee28144cb877d07de06a2069c0c300aa34a4110873d194e348402e82c91a3e119c01e8371074a114c0448a3b01b230ac5f984c1164e048c5fa88cd053e034c204892b06b503b65fe84c081b328ec0618d1f08ce34841b8805d059200f4044845300aa34a4110873d194e104459f81f311b601d406c80d3125630ac5f9835b07fe2b3c20540d99a3e0a9c1db89e1074e0ccc50781ea81a728ec6538ce915a22b9c66e836d07d619cc3528aad05e61eca05ec05d1a4234a46928be51a46030c1108c2d002a264c39e81211789005661682c9056a347c1e580150179023668f8467007a0dc4560405d80ba01541f68d1a80b330ac02c405d9a42015468d87bf1a4a01746158429011a301415480d31a460b9c6928cc3138e1c1c59483ef08f228d2069c0c301a601541718d2481a730b4694408d9a4a01746618d2100aa346c3df80c31a3e119c1b880d31a4634a406c8d251a36348402e80d31a4601543df8c2b011903663e68451080e129448a827d0d1a26e2069c0550186034c1718d2481a730b4694408388121d742f3405d9a4a01740618d211a52020c0698c2d1a36301415480d881a7346c61587bf1791020e0618d1b1a42349402e8c050552020c6948c2d1a3a348c12d82210952170c39f80c3185a348c12d84a9070e117424a82211a4a034c691825b095212541c382211a4a030c3a888b707ea101420184ef16460872069c85d094a0e8c2288405080611ac06940d99a462c9c0c681a081a724c416082051a65020e68d805d180a0aa469280831a420e1c68d805d180a347469482211a4a030c23183f908e2130c22c84a5164e1e14245832915ce2b7c21e88b08107348c14a8a3b15de372459287ac80bb34a402a8d1b1a421efc0618d1f08ce0dc402e8c2d14f611446918407094a020c69280c31a4234a402e8c2d1a46347c02a8d1d06e229ec203846708a212941108dff0d660802041c68d10ba077c2bf82eb0861017668d831303722b5c57289a713522b747048d1f1796020c02e8d1d1a5208846928d2100aa346c3df80c3164a105442e80ed022615fc11482eb02d227c45f6889080bb020c68e8d211a5206e45ee908d15ca) (ReplayFast.packedGroup 6 0x3482023c6b91856011c316800b003e3482023cd1f02da138c68d805703321c22016c5d10c5a08544e78d1d0e7a191450a8081101e239c0ba400f8ba2002c10a80cf0c5a1954048800f1a3e00b400585d107ad00b64e7816d18561c242718878804b0694384400f801618b400f8d20801700047d7862d07f2100c2028d2321763494866860d001e260c49889331a363d8c7bb864f061e0d540058985095600b468f90770d7642340238d1d1f8a140418e87cb18d21d1c54281f500b200942e887a901ae0acc43587f721de147c13289a521a62d94431838d148d00960238059005a100c202800f1262014c0678001058a101c1fc8d230806101400789311306346c016862d0626347c4a98d21090a349410a8651009a34843168a9708d60fe485d90cd1a4a348c30680011f5e100c202800f12663ddc1aa89831ec60c3c68d864f130a12ac005802d20ee1aec0238d1d0a023f143e58c690e8e07d489790ef037e347c24280cf0ca2254c8468a85063a24c4602819d080e0acc3fb89d1023217d4066806119d6234466f8b15053219f40e580870aba26dc198809d0049018668d837680b334740008215011e165c50840539a3e06741c58bc4809b348c5eb80d7155e20d433e855d0a2d009601283c6808f18b40678403080a003c4998a15042a0ae4023862d019e100c202800f126628544c18d1b033a0fe469184071a4a1e246618040808f100c202800f1266067469283f91a46101c615879f19861d1452d402d88ce003c20284031306346c498862d1a42150c189400f9a4a101410a80cf0c5a24dc35c86551a3a00b4147800f00a607cc0a28147008e119c3e98059009a19b40ab8d21090a150c67b80f500c2021c03f8579098a30ac5ce89dd10b20aea07acd21020a0474571406188ce0b1407a8a5301f5013602680cf058a00b40298215080a003c0f98145008e348450983b6809b1e84029862d019e24dc35c87d3028e0bac690848500990166507866717fd011e0238d1f028e1014016800f00a607cc31680cf126e195417882e10d7234941fc8d23080e08541628d21090a1cf4328895317fa17ac02c80610aba173447d80f91a463484147817f023e30e40d840f987920efc1f1810501f2197a030c62d019e000435c893705c2014c0a38d1f1a42085439e8405005a003c0f982c505d6011c2428bfd1a4a0fe469186550bd6016420388c5147e018431686551a3a0854067893705d60bb439e86b50fcd01861df832102fe142403f8061120226dc0ab834309fa294420440f9807e03e208fc03f04c50166615857b1696117454b846b0ae9013602c83c6808f051c10a802d080a003c02981f30c5a033c49b82f105c2047c2f58d21090a01341e383dd07c2011c699846b10a9051e35c8d2118562302029c6b900a60e2c690838706e2347c61588d680a7348431686551a3a349466180cf126e0bb435c879f05d6014c4e48147022204543868954828f34746928cc30f3e0fe4691840718561f4c51b880112c6102450e8289159a051c2944053890a18b432a8d1d1a4a033c49b82ed0d720bac1fc8d23080e347c3288053042a0ae2029c053022a34746928cc30f3e1c344aa40539a3a330c3cf8d23081214a40a382890c821c341178c2b172500b6202802d07063482016c02d081a18b4067893707f2348c20284030302346c0c48d1f180a348424280530ca202ec01f8c5e8313119c0198b4f020a1e1a0c0c40d0f4a3482016c40d051618b406789370caa347417586b91a4a00b468f8991133e11cc32a87071a3900b60168d20812b34640618095033206542068d21042a0ac4692873d1a460e2c1ca8181081a346410a80c3056234941648d230716119c2078453159e2b94346808d0512102411684fc8303347c4cb89911326254c21c8457039612941ad8408812b34846928d23030202543528d190d72085406182b11a4611a42338d1f1322254c14e87b30a2a27da04ac6a50226346435c80c3126e085415882c90716025468c86b9042a030c158873d071616b44cb899108a212941ad40959a3e00f416a808d01e62b94045875b08ba114419e84a500f634744be809512fd06061c58d19018608541588d251a46102427e821f0302348c692840912c613f20c0c2890d1a129456b845108d2119c68f89970302021c29441819a4611a400086b9018624dc10a85290c3a1b840cb855d078226d412b8692825f1a9439089f70ae20a3c5b1840d0ef607240188817106204ba0b4c9150f3e27d450e416780fa02a40558d32829734742808fc51f5e02fc05c810f0295058e68d85570ccd01de5ff856f00ed055668f90790c22005c35f415186063ddc327849e80530b1468d89831191006600c8d21076e00e42338029078d052e181836e826b0f9423181351a45050e7788faf0586268c49d8181034d04d668f89530471049e7d780bf0172086c2558f771a363d8c3278c3705250146079876b00a100de68d82d3006e0ecc42a40b7816e118c34041239eca052c68d40779a3e346c1d383b7029e059c03b824e8243348c231812681ff1d443b440fd947643ba05ec39d01790176558805c817b118405e40ef827e4232076c45b11be115206ccf77044d01760e8885300b9034e35287ab0f650346866907905ae136486989a504a6074402a81bd05ca11841ce86d707f9)))) (q (q (ReplayFast.packedGroup 6 0x16d42ae84070c3a27a435940cd801618b468c8d21001e349402c807b000e1e7435c83871856007437e8025090e10245ff8215018603345cf80cf080e217428684a516322c145bd845109120242067cd250fba2c4c1ca8d1f10ba15f44a9805c819b18b46908d19070e30ac69280c3141601ec02c821514be30a42c687a102ae19b40668d25081213fc203840d10ba0a2c252827108a21b840fb40cd8fba0e544a240918c72187202ec0f707dd007638680910cca067a007cd19000e1e74012807b00b218b40078403080e10144988b251a4a1ae4586805d003a0164690838700f6346400080070f3a00940078407080a100c49886b91a4a2c3402e8b25042a030c29a859d005e2ffc05b401d9856024400e40b78e1a0f6c1d6858c81232ffc0af84ac80bb34946158487081221744e68b8507be1c62007cd19000e1e740128d21070e016402782150c5a003c59f8a8b1a4a16d45928b130ea2206c42e86ab0c9a0bec38c400f800e01ec3168d2514762c940078951153a03fc120400f9a32001c3ce8059001d001e0488d1d1a420e1c68c8215058a030c3168d2500ba16f44f980071a361ef41a887b50a6a2c4c1468a2504fa074c68f896917fa036c08d81390f5e10e462f405d9a3a3494661800b0e0e18348668091167e3f0c03d851f228244bc6908387211a01640278ef1017e34640008faf017207ec10a82c5018618b410d879f09561f2c34289c112da007c6348b9b06461d1c85d81f500ba1c1c14586ab0f6a2c4c1b9857d10d204ec3fd80cd0511017602e84a5161a2c645828b13152a11441bd859d07ca347c4da80b712a625bc14488fb1846033a02ec0bf0172086c2558fc30f9631a46928d1d0f3e330c30690cd04fa25a40b08fef0ff60c9c68d80d9027e2a7c3fb801521a6017206dcd1d198610d40b040cf914e18e2066c8711a3502467e18d1d00f6147c8a0912f1a420e1c8468059009e002c77880bf1a3200047d780b903f60854162862d1a4a433430687071986023c10d879f09561f2c3428091033606b40d78d1b024e036420683230e8e2c4c13e896312d225b400f8a471736313c07690bb027e1fdc05a8fef153e0054869805d9a4a183462983910d9e330c02e83ed134a03f450e40b59a3a1c1c2be8160812334743cf8cc30d7230ac1b083e9146d023e69083871a32000410a82c5018618b42de89f3000e07b40c88d1b0aaa152c68f83510b5a117414b85c713ae1a4c20681670292092203dcd251a4218b41c384a90122081468c86b9018624dc02c807b0812085439f808f029a13ec61580b505820ba442e8b0d08ba34cc2e140b59a3a1e341b084ff133d024602c807b095218b468c82150e7e34842e88387035a06bc20685c116261d4442e407b8c5a3464690808f070e01ec20d83ed1a35023e25483870eb216f203dcd19011e18b427d8115095234841c38059009e1d643e9807b0d5630ac1cf8b26811f1fec2de83ed1a3501ee61581ce80c3157451f40599a3201643ce8d1d0b7a030c005862d1a4a0a8c03d800b1a3201642de879d1a3a0a8c02780c30c5a1ef414184a506f6348468f8387185a114469183e504ee2ff4030407b9a36348461685f880c304f414e87b280b3346410a80c30c5a1cf402780590afe346a02cc6a5009e100468c80010ff6066c0308faf00163bc405f80b91dc20444089848f020612ac0fd88491eee24ec1bf837906461a940b8804f103e05cc418817b02ee3d942b681dd0e9a09cc68f9077225e1f94395860f0316348c85d90ef05663494866820f0c1a01ec0df87f71a3a3f144e8893f096a434c4d28369011e0244030800b0d4a34643fd81770c5a3484027874d0e56349403d8d1d103e1f9469182770336085435b88310ada347c0ee82c5018612cc02c8bfd11fe2644097843881232ff4311408fa282147c02e40619a321294352804f018618b46928b0d1a420dec1c38c2d1a3e114469183e5080205cc0bd89530cdd016668f86a5009e2ff43d8895317aa1fcc40881730cbd014e44387ef119e249a027cd19018618b4016401d8482067a00dcd190186282c00084630baa1fec10a82c5003a18fc00d404d9066157447f86931a3a1d44383879319023194342402d85d6243c218401f850e0f6468e400f87da0a22005cd190c5a002c0078d1f003e3482007c00f019e0854316873d001605b45e2400f801e002c10a82c5019e18b405a802d1a3e01340128c1500b201844a9808f1a4212140d58651009e00b468f800b0c5a033c0b6404f82b21ebc14d803f00a634840d584b3083215ec1ca8d1d1a4a28542178975081211dc15388710d6a013a029c0910aba0e544dd8b3f097a1d443a18053153634741448a150f3e349405bc1871a3a10bc37f8a5c8123347c60a8a0501ee1e041cb408f89323482030c00b00020b1469181210baa118c0428071083e027c1fd80b680b30e1c690405381220862026c04d070e3482026cd1b120e18b43fd802d1a3e002c31f8456808f18b42e6846b058d00b6005862d003e3482012c7d70f761ae2007c00b001e18b410a84a90ead003e00780010ba2002c10a80cf0c5a273c023862d0016013400085d10c5a085400589cf1a3a0b14067816d005a2c041768d1b126e06744358c050a9a009469088d1051a2f0c6168d2502ae348c118865d0d22036a026cd1f003e) (q (ReplayFast.packedGroup 6 0x30c316844f003a0c4c68d4025807a1bbc4c1401d9a3218b4061843108ce11642278007042a1cf435c82c50dba00f4377898301e60b5411d80a10b6e26ec049816718562f24415401b9a32000431680c3086216f435c8007042a0b1400583f90baa14bc2318b9b010a01c4034807d083a03c4015805f0046070c13a81b3000a06ec0db81b50266010c152815d0656056c21283590146026c098846d0ec2159c00f807304aa0a8200ccd190002085416280c31a460fe42ea8463010a01c4090841f00c6027c0158274800f34640008215058a030c0188059009e346410a80c30c5a34841c3807b000e12cc2bd801d1a3e119c0858d251a36011c5ff802500320e543ee8a3b0036006400384b30c5a104200dcd1d0e0e14ac00d82a7061226044388333007e1ad448e8a01060900c669183f90baa118c5cd808500e2107409080650da900666908007003a347c68c8d25028215ec2598387009e085416280c30c5a100c20289310d7222f42a480490bea125416080191a42012424a801d1a3e18b41c380070966100c2028931117a152468c86b9018624dc692814108ce0854005833b12fe11fc01840198032347c23f853d067500661bd8b0d0e560cec47e83c9078e0d3435a816b14e600642f1827480933464690908d003a055468f90cd1a4a183430890790002002c77880070216011c0938a8508b601ec89783f921760acc3fb83910c5a0e1c2598403080a24c445e85490d72030c2bd8d1b0c9e3ddc7b1814108ce3b8410a8faf1a3a3f0c19d80491a321ae46908d2508ce0854061800b0c5a120c19e8b0d02521ad41df83c7169e0e6c1e9840d140205fa024cb3904e6218c5b2808921a600c421f847f21de2b244d285b104a60ff41b486d716b602f2018c54906f62c3409487ff0d6a04b406483c6803b3494690804d003a1254003862d0be2120c51882ef00f612cc5fe838700b23464061842f0062100c20289310d720184024404d800e18b410a833a803b34841c38d19018618b400e80e908ba039c20184051a4a24c42d686b8803b01ec6908007096618b45fe857b070e01640278d190002085416280c3003a0fe42018407080a349449889370d7222f42d680470092157447f8d1d147e1c1c462806f081201343c98b31179e0f7c0b0406f8c960e6425280a508a21944235852902ce2c0a00ecd250c5a001c259806f0c5a002c68c8d21070e2c4c03d8215000e12cc1ca8bfd12a6030c51d8a41147a382c2f287f10b6a1f7421c87510b1200743fd800f1a3501be0188410809334942d6840712a60e1c02484090c3a11442528d2508421bf449a404983ce07ac5ef8bcf0a2607940e68b60808f001c259808e806318b403d8d19042a001c25983951a422ff44a98059009e3474383852b003632043c98b6103d20d0200ecd1d0e0e02d42be844a80371c1c1c38b130812192a007c339065e13c45b140079a420e1c68c8215018618b40038495001e346c0cd82c10036011c00e8d19000e1e740078d1f1a420e1c68d862d042a030c0cd82c10ff61254018807b00362e9400e8d1f1a32003c68d82771a42001c24a8001042a18b406a80c701c2171c2f68a270d262cfc5fe8b66806300c431f845c808f01240738533008e34cc2b98b3f119a349200dc01d1a3e18b468c8001042a001c061800f1a36066c160879d1a420e1c00d875f092a016402782c500de007468f8aef1a3200040038d21070e003c68d801b04ee016410a80c30c5a34942048a3b12ea2c94020867d0aba0a243a884ad010e284400285870a7209d40c287b480df1174692840900de101c01880d5018e171c142824d049605240a78087081a14a4017865100b6129400288e480df34941c3845d089e2c4c23589cd009214cc6998573167e0b9c06080ec8063346c0cd8387009e346410a82c5018618b429980471a6615cc3da873d111e00c435a8207080101262e385ed0b0d007668c8001001e346c3fd819b000e1e74690838700b2013c10a82c50186002c0b1806f18ba15b46158a25044600f40798d25009201fc11f805b076e001436c831f01761ad416c840905121d6c37e8267161a036a007cb271a3234841c380c3001e18b46928001000e01ec02c8215058a007425f80cd126e033c20480b70dfa036c68f907701ea007468c80cd018634841c3802f228201ec28f912f001e43bc50590bb0c5a4334692860d00023ebc0058ef1017e02e4003879d043612ac0fd85010c9e3b847bb8059097e033c05b871f12760dfc63483230e8e07d40df86cf042a0b0435c845d004a1254846804f058a14c4004804701ee423454290bb1a421fdc10182b304e6263462c84331ec6171c0a7824c81ef274455882ad21a603dc84e909f131a222462c843314560abc2e3824d144e053c60c8ca105e903de5b28863148e09cc0928f631f8a2cbc44740f58f6a03b629a807900e6095428140db9a32030c31687dd06a60dea067cbff07b502de68c80011a420854061862d051219044a88a9d153615743a88587081a00bc5ff80b6819b150400ec62d1a3234840078d25070e030c505807b00b2013c10a800b003a06b40d7840d074a10e458983951a3e1cbc4a98c150e860a242c580f718b620d200ec62d1a3234840078d25000e1e74012807b070e016410a80c30d7230ac2438409003a03343a88dff095a) (ReplayFast.packedGroup 6 0x326c240830707162f44589881108061014010404f8c5a34640618d2500361ce42528019000e254c5fe804d060e00640078d251a32030c10a862d0e7a00943838047006e23b4473802d058a0e2c4cb899117a22c4c09b8403080a1a8c01083f310ee163a026c62306ae197a024c047001e00dc47688d117fa346406182150c5a1cf4005802d1a4a0064086811305061a9440f86950416006c3d9871102f220445e88622808f003c01b88e70f1a3492012ca41147a04dc08080248077254c59f84a3085607ac0ab8409048e18742ce87cc806f001c1bb4031910e1f1c27a8288804b29fc01240279a4a119c00d885d080e28ec3e640258f820f0a00ecd2515522c14210401b88ce009a007c01b21763fbc68c800100163bc42de800701860854316873d08620bac00c82c5001e100c202849d1a363d8c00e912f006215fc01287811a4a10243bd912f217643343068faf1de202fc05c821b09562eb406581510c1e07d42038ee10e7a3ddc5ad804321763484846813f0fee0e44035864f21763ebc4e8808921de00543938aef044a0ee40b2855d0a2e1ff2012cd1f08ce2d6c8668d250c1a3ebc05f80b9043612ac5d680cb02a2183c0fa907904261fdc1c88d1f1eee30dc32784071a424234308886316ca022412e8313004a43bc66180468063006c85d800f00323fbc68c80011f5e002c77885bd080618b410a80c3080a127400e8037000e10c401d8030808f0c44068404397fe34948a08b27185629b408b85930716144c24489cd10422c64582809113d500c6175873d080e346c23380311a4a18347d790cd017e02e410d84ab175a032c68d8f6302a2183c83c821317fe025c26090ee806f18b40058d190186001c00c80010b7a10c417582150e7a003c2038403080a127468d801d1f5e3fbc00d803b08ce349401380368077346c5ff90bb219a34943068ef1017e02e410d84ab175a032c7b181510c1e101c39e8d1f20ee0d0c1098023062643bc04b402397fe34948a08023164e30ac243858d081211ba01bcbff1a4a30ac5938025065219246ff86b280632ffc0118024804f2ec44f5402597fe30ac243857f14da0c4c42e838b13d1008e2218b270b19007600784051a32030c00082150d720b142e8801d08ce287c0118d190186085400e831b08ce001c00784030c5a101424e8d1b17fe16f439e86b90032009c68c801d0636119c2e8800f080a18b406184310d720854174825700760092013c0271a4203ac260833c804f347423385d1080a101c39e8025004e0dc469040278ea2119c68d8d25004e00c2011c8dd02a601a427484e1081a246c01183af076e3482018cd250e0e0d9c4f4864a804f2abc555886718560702012c69303b2133c01384af00460eba00ec019001e349430690cd00163bc468c80011fde16f400380c3042a18b439e801b21763b842018405093a41dc01290d3080e346c01890ef134a3ebc7b18151017e02e410d84ab175a084c3fb8d1f0a3e1744065860f03ea10c4175826501ca34748a084a306ea141c2858bc50fce00741c589d880632ffc26040258ba23ddc7b18c371f5e346c0a8864f096a0c441dc8f071e0a266c3b0812b15722a7c06c8fc30f52035c0a88b6510c6423200ecd25185612b4243857f10b9003e00e8d1f000e346406182150c5a1cf45fe84c11a32000435c82150c5a003c0cc80250ba2015c33040259a32000435c800f21de007483b8d1f1dc2006c85d80070186085431685bd0e7a10c4175800b1de2086c7bb8fef00320b147d78025038e193c01882c3028624ec3e58f051f8a3f0c12c826f04da093c1e2807301c6009c22740319a32000431680c308620bac0058215000e00647f785bd0e7a006c85d8ee1003a347c83b90ef1de2003c0128d25225e3ebc05f80b9043612ac5d680cb09a6183486681f5037e084c3fb89d102321dcc2ae80310b6a1d442088bfd12a634743838309006e265c02e8094804b44bc7d78ef1017e02e410d84ab175a032c2698d250c1a43340fa81bf0086084c01287f70aba27443b98118804b44bc77880bf0172086c2558bad0196134c692860d219a07d40df82130fee274408c8025164e2f141738ad50716265c5be844316260d6c479867880873ddc7b28c3704363ebc1af850102450096558836903de01540de8b5b0089003e00e8d1f1a360094897801b217641dc7f78d1900023ebc0058ef1017e02e42de821b09562eb47b18151042643bc00c8953000e2ff406584d301860854316873d08620bac69290cd0c1a07d43fb81bf13a204643b9855d006216d420887511a3a1c1c18480371a4a1c1c68d8d1f12a62ff4061838b1322113c58983e50cf2010c5208e0b001e1622021c835137100de39e8a6c8063347c4a98bfd167e10ac419877b1a421f3421c85df07de09e409a861d071629fc2048b1302fa0a745f640259a3200042de862d018610c410a800b0942203c04088dd015202ac12b807d05f20bf42d285fa803b001c68c80c300020854316873d08621ae41628467003a037422c844f015a010c36e80f305aa0094018808b014200dc12485b7038a024c13d8c2b1791010e68c8d1b0c5a030c23380dd089e001c189403780fe00f42e3823f1a66157c0ea803703fe029c13a831f075d00c668c862d0186119c22780070625007600e83711a41007668c8467000e))) (q (ReplayFast.packedGroup 6 0x346a011cd19003e17442ea855d001e002c31680c31a4a001468f801b0e0e15f400382150e7a00b400c802b1a4a1c1c2be828d005e346c0118a3d026d00ae013802a805f030c51240239a363494383857d0ae204dc01189490456253401784f90cea087c01888ed15a500be68d8aaf0812219c029402b9a4a30e401240279a4a006468c862d080e28ec1f78a7b051e246a011cbff0f022da416f899f0131007e007800b0c5a34640618d25000a347c00d8019042a1cf40168b2700461dcc2038d25004a007c61c40259a4a1c1c2be8c2b198605a4213827e80473494383801b119a30ac661879f1a4227d4013401f8e0e0004520872110b2068c4da828703c5001600f80051a36001c5fe80191a4a003c00585ad1a32030c00082150c5a1cf401682c5178a0fc46158b271a42239c4768c2d0f1a1c440698023119a1e541c981f08047265c1c58d250812008c23489af13d62d4432040238812254c0e585290aba021c41e824702ae008a00fc01912a6001c5fe8d25001e002c2d68d1901860854316873d005a101c5208e0b178a0fc40048c2b164e34841c58a7f19be239c4768c2d08722c4c083879b003e297c5aa893909ea162200fcd19000218b42038019042a1dcc2e6855d010209146928e0b147a29040028953000e2ff4007800b0b5a030c01682c5004a007c316800b1a32030c00082150032003c6928407010200943b9855d147a29040028d1b12a62ff439e82c502020a2c4cb87b907861a3c01f802b167e07cc0f58ad5144a1bbc0b7875b07ca220a015c10102ae101c3b9855d048a382c5208d1b0bca34741b980b10b12021c0c9824f11d20d2c10686f3128616a43c9834e803f0fbc2b8877715aa34843e6843908ce16240438503003e1a9418a87b2803f000400f838b162613d4144823706920d2c249869c803f348432d8b7f0ce2308411e83490512007c34d84f507820c045828337013a28ca012c4070ee615741228e0b1482254c5fe873d005a2d8c2158b61166615c42f283c514fe1aac3dc8d1d0ea21a3c21687071902006c05885891132064c14440058032346406182150c5a1cf4692800f006e239c4768049000a0fbc3bd8106800b011c007803711a2346406182150c5a1cf40168005021a044c2bf8711041500160028b271a4a30ac56d8d190186000410a862d0e7a003c01b88ed0092239c00c8953058a102401285d10056055c5ae8bf68057041c24b870303461a8c26584ad0081009601181570ef6125c38181a30d46091c2ae842280472c9c5fe8329020e0a243858496800b002c77880bf1a3200047d780b9004a043c7e280470a02003c01b88ed11a2001c66f8ceb003234942d690ef17fa030c10a862d0e7a00b430690cd03f60b1412283930bea42ec897804d009e019c015855d11fe277c59f84bb0972101420680211a4242341c4821b0f9631a4191874703ea06fc0118983009600bc35a816b0306016c002828910ce1e0451688168047086c3e5912f1a4a16b48778bfd0c1a43342ac80d90532291c09f87f713a209740f78055037a011455880230ef6010a015c04d009e3464000862d008e003c01b8393042a091400580c30e7a23b402488d119be33ac00c895317fa34942d6802d058a016435a8d2100761044201840500ae1bc414c87910c3a29c43e1803f005613d4220820b0b56244202cc95317fa1d2462a87030ae210dc0f58c1905121dec119810880af030c4c5898312060e0c447404f808e003c01b88ed11a22ff468c80c3042a18b439e800b005a349400c82c50222043408986a50d2a082c4328711011a188c5e88346809b002c68c80c30c5a003c01b88ed0032254c5fe802d1a4a129400d804d1a3218b40618d25160a011c0078037042a17d466f8ceb00321cf401682c5193623fc4ef804f090212e420286b500421002027cd251a420cdc58284a50bea003c4688cdf19d634640618001042a18b439e80190aba326c47f89df090212ec02f404d809e1a9434a87b302f20132027cd190c5a030c6928047094a08540038245072600644a9804f155e108a027c1cb0ca20e2c1834049932e22ea01dc953167e082401d4025808e003c01b88ed11ce23440038cdf19d600644a98d25001616b468c80c300020854316873d005a0b1438380251a4230b4024804f0f66126c3dc86b5094a2c1400d8059007e0184007803711da002c692804f0e0e126c024801908122a1c54480570f2d01863c8855d19361204030833711fe12ec02f877280c302cc6158b2719861e7c351896e80bf10341c489eb00960f1c2358699013a092202cc62d001634640618d250e0e003c01b88ed009e126c00d8b05094a012400c80070b5a348461682150e7a009402388d119be33ac4a98bfd00b2013402f800f11a2337c6758d190186000410a862d0e7a0064162855d1936120449387f502ae0c5c1308bc304b2277c49b84031305017e0e589af060d017600288ea80b32aac12884090f021fd2027c04f001e00dc024862d1a32006469280c3042a1cf4012804711a2016458a871107d9016669287070032102421040578c5a011c1c981f90031013e024862d1a320064692800f000e16b406180371a4230b410a873d004a011c4688cdf19d6254c01682c5160a1ce4027803f00ae346406182150c5a1cf40168b150e2221c202bc4090f22) (q (ReplayFast.packedGroup 5 0x3464000801f1a3a140477880bf1f5e02e40878fc50c5a030c0028d1f0036119c83c8007042a1cf401680190c1a433400782c50a3e00246158b27002e349400186fd0026007c68e862d1a32030c0028d1f08ce085439e802d001e00641628a0f17fe346c3888011141e30ac68f86a515b21e0c20081db074e182c0a780508023004400f8d1d1a322ffc68d8711141e2c9c61580030616004c0028d1f08ce030c10a862d0e7a349400788cd0f2a17d4690851306e220a41d3860b17160f4c155806c8023004400a83a6802f1db41f88a6d21de337c476838b015e24e45048403217600847bb821b01a634843e5908d0c220cf41d08c6902aa2a140fa82b30fee09944d290d316ca218c52380d905aa005c41683ed0a45005e68f8289002225441d3873b16d6157c2c6855d144d00561b88d20802319041ea8d208007003400f8d1d0c5a002c68c80c31a4a001468f801b042a1cf4016800f003215f401380091856108400e8aaf155a2aac0088bff17ea2fec4968d1b0e22209414480830876000a008c62d001634640038019001e030c01682150e7a00146928d1f0036007c68e800d164e15f40138421155e2aac00b8c2b1a3e119c16280c300220df400a802100fe192468d80290096066435a80350802283c4458b06802f30ac162876d07e20e9447680c5110e19242048d1b08be233200ac2c501862492009d0cd003234943068d190002004c04290bb00163bc400f80051a3e00f47b1814b20f23ebc7e283030f9634742808ee101be3c142bb8a4701de1fdc00b84d303ea119468d864f0066001c061862d058a0c4c87783a504ca03144d28d211eee434c84685b10029004e0028d1f1a3200f468d80070ade030c00082150c5a1cf401f8981007200cc00f8d1d005a349400782c500261bf41898377074a234406285370c4a01741e64013800a346468f800b007a001c2b780c3042a18b439e803f13020034692801b005a003c00c857d004e004c47683f08027349444384090841003600f8d1d0c5a002c68c80c31a4a001468f801b08ce001c00082150e7a003c162800d00260a3403c840500e601d406e840f0616160c2be8d210ae2008c3168d19018634940028d1f00260374006840f17e60062011c271004629bc4018025007e00f44ea8662804b0b1406180f08047283c03b401f8c5a002c68c80c31a4a001468f801b042a1cf40078019058a1c1c2be801f0aba17440118025051a01e42028073005e097c68d891117fe0b7c09b40258c5a002c68c80c30032085439e80051a3e007c2e8800f1a4a006c383857d058a009c69287071856330c01281690e4221640d181f90dba) (ReplayFast.packedGroup 0 0x6948d250016000c37e8013001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408a000004000000080009000000000000000084000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408a000004000000080009000000000000000084000000820000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408a000004000000080009000000000000000084000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 86, 91, 156, 159, 175, 206, 229, 231, 235, 242] 0x408a000004000000080009000000000000000084000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
