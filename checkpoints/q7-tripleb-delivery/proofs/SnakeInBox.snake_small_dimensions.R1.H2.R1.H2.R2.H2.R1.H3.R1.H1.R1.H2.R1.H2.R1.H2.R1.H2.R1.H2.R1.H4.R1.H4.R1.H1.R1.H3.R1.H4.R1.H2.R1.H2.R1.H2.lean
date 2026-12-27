import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xe61ac31843) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee39c6b8c7)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xfe1ec3983b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xe75c7250)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1bc3382f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x121892)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xde13c1780f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x102dfe260)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1d61bc3686b) (leaf 0x128649276))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xbdd742e6)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15623c45883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf5de4258)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1da394668ad)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x144e82286))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xdc5b124a)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xea1cc2a853)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x2bb))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x10de14426)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 15 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 3 7 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1398c2))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xb4d62234)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1021fc3783f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe214426849) (leaf 0xee5d5254)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d632c5586b)) (.fork (leaf 0x1e61d439833) (leaf 0x13be704de))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xd4da2246)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x620bc1682b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x10960b264)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xe21b43582d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x11f80e)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x640a813024043084)) (.fork (leaf 0x12223c46889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfcdf23e2)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ea3cc698b3)) (.fork (leaf 0xee1cc33857) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x12781e)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x17e2dc4f897)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x11361f26a)) (leaf 0x1ee35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 1 3 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 17 6 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 28 3 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c23746d8cd)) (.fork (leaf 0xde19c31847) (leaf 0x138840))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb0d5a2b2)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f23dc798d7)) (.fork (leaf 0x10c17b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xea5cd252)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1408d0))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xd0d9a244)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x105603262)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2023846e8a1)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x11e80c)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x5702e)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12e8ac)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ea1d439835) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xdf5b724c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023e440879)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x110e1a268)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 9 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xb8d6a236)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x112a23)) (.fork (leaf 0x13224444809) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xf1ddc256)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1e61ec39853) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd85a9248)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x20230440841)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x133836)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d239c638a7)) (.fork (leaf 0xe21bc3582f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x10ca17) (leaf 0x120810)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1322240c809)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xffdf825e)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe45c1380)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1722dc5a8b3)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x115623444)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xd219c31827) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1de3ac678cb)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xf61cc3583b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x129822)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xced96242)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xea1541a815)) (.fork (leaf 0x1ae27c4c897) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x103e00260)) (leaf 0x1de37c6784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1d61bc35863) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xbfd782ee)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x85)) (.fork (leaf 0x15a2744688b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xf7de825a)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xf21d439835) (leaf 0x145e84506))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xdd5b324a)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xde1ac33863)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1348b8)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 12 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1fa3746689d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xb6d66234)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x18622c41803) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x12b8a6)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1e61dc39863) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd65a5348)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1622b41882d)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x10a60d264)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1da1b43584d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xc758723e)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x12620c09803)) (.fork (leaf 0x14224446889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xfedf625e)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x106a0b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xe35bf24e)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1ea3945a8a5)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x114621440)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 1 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 28 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xce18c23827) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0xb2d5e2ba)) (leaf 0x34c3985b0ae15029c43026))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1021fc3d85f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12a8a4)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d239454869)) (.fork (leaf 0xf61d439863) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xd2d9e33a)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x14227c1081f)) (.fork (leaf 0x1422644b889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x106e06262)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1d61ec3582b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xc357f2fc)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x79072)) (.fork (leaf 0x19e2444788b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xea15422815) (leaf 0xfbdf025c)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2023c4748b1)) (.fork (leaf 0xf21dc39857) (leaf 0x14968b288))) (.fork (.fork (leaf 0xa213425845) (leaf 0xe05b924c)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1ba3344e88d)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x111e1c268)) (leaf 0x1ba3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(prev h 0 6 (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf21a433829) (leaf 0x126645274))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xbbd702de)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x110a1f)) (.fork (leaf 0x19226444809) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xf3de0258)) (leaf 0x1101c7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x12589a)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xa213c2684b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x2b3))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x10ce12422)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ce31c53867)) (.fork (leaf 0xde1ac3382f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xcad8e240)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xba1340e80d)) (.fork (leaf 0x1aa2744a893) (leaf 0x151872))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1308b0)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1f23d4798b5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe65c5250)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ee3cc5b8b3)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11762726c)) (leaf 0x1ba36c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 19 3 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 7 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xee1a433863) (leaf 0x1378be))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1da3ac668cb)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xe7dc8250)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xcdd94242)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xba1540e815)) (.fork (leaf 0x16e2644b893) (leaf 0x152874))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1035ff260)) (leaf 0x1de33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1d61ec3686b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x11d88a)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023f460881)) (.fork (leaf 0x13a2444688b) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x12d8aa)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x145683504))) (.fork (.fork (leaf 0xd613425843) (leaf 0xdcdb224a)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xf61cc2d853)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x2bf))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10e615428)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 15 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1c23746689d)) (.fork (leaf 0x1ce19c23827) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xb5d64234)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x12622c41803) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc214426811) (leaf 0xeedd63aa)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xee1cc31853) (leaf 0x1418d2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd5da4246)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ba2844e895) (leaf 0x185703604))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x109e0c264)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfa1b43582d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc658523e)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16224447889) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12f8ae)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3cc69873)) (.fork (leaf 0xfe1dc33857) (leaf 0x14c691520))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xe2dbe24e)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ee35c5b897)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x113e2043e)) (leaf 0x1ee35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 1 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 28 4 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xee19c31827) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb1d5c2b6)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1021f43a86d) (leaf 0x159eac292))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xeb5cf252)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f23a472869)) (.fork (leaf 0xee1d439863) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xce12423843) (leaf 0xd1d9c244)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xf616c1d81b)) (.fork (leaf 0x16e27c4b817) (leaf 0x154878))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x105e04406)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xc2d7e23c)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x5d03a)) (.fork (leaf 0x19a2744680d) (leaf 0x168eca592))) (.fork (.fork (leaf 0xb215422815) (leaf 0xfb5ef25c)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x2023c4778e9)) (.fork (leaf 0xfa1d42a835) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xdfdb824c)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023fc4087f)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11161b268)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 0 4 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 9 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 27 6 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xe21a433829) (leaf 0x125643484))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb9d6c236)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023e47a8e9)) (.fork (leaf 0x19224444809) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12c828)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1e61cc31853) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd95ab248)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xbe15c27847)) (.fork (leaf 0x17a2744681d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x10c611266)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee3bc73867)) (.fork (leaf 0xe21bc2782f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xc9d8c240)) (leaf 0x1141b3))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x19222424809)) (.fork (leaf 0x16a2644a893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1005f93f0)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfa1ec3983b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1288a0)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ea3cc5a8b3)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1368bc)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 7 3 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xd219c23827) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1be36c6b8d3)) (leaf 0x1111a5))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe95cb252)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021c437851) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x122814)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e27c4b893) (leaf 0x153876))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x131832)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2023846e8d9)) (.fork (leaf 0x1d61ec3786b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xc0d7a2f2)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x87)) (.fork (leaf 0x19a2b44688b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xf8dea25a)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1de3ac7386f)) (.fork (leaf 0xfa1d439835) (leaf 0x146685508))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x12689c)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xf61cc35863)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x110619268)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(bitC h 17 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 16 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x398370680ce18823026) (leaf 0x13a844))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xb7d68236)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ee39c5b877)) (.fork (leaf 0x18624c41803) (leaf 0x14b866))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xf0dda256)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xf61cc31833) (leaf 0x13f677282))) (.fork (.fork (leaf 0xa212422809) (leaf 0x124898)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ba2844e81d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x10ae0e264)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1de3a473867)) (.fork (leaf 0xfa1b42682d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0xc7d8830e)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x18620c21803)) (.fork (leaf 0x340580a012223846010) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xff5f725e)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1021e42c839) (leaf 0x14d693524))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xe3dc037e)) (leaf 0x10f1bd))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x17a2ec568ab)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x114e22442)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 14 6 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ce19c31827) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x11a804)) (leaf 0x1101a7))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1021fc3b86f) (leaf 0x14a864))) (.fork (.fork (leaf 0xe214427811) (leaf 0xed5d3254)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da3ac5586b)) (.fork (leaf 0xea1cc31833) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x123896)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x15a29416825)) (.fork (leaf 0x1722644a889) (leaf 0x15587a))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x1328b4)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xc4581300)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x610a212422843084)) (.fork (leaf 0x19e27c4788b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xfc5f13e0)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee3d4798d3)) (.fork (leaf 0xfe1dc39867) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xda13425845) (leaf 0xe0dba24c)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x17a2d44e895)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x13583a)) (leaf 0x1ea3544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(pinD h 1 0 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1d21a433849) (leaf 0x13b846))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xbcd722e2)) (leaf 0x3542e8570ac1562884502a))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x11e23445883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xf4de2258)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xdbdb024a)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1a233c2884f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x2b7))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x10d613424)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xde1ac2782f) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc611421803) (leaf 0xcbd9031e)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xda1341680d)) (.fork (leaf 0x16a2744c895) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1025fd260)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe6dc6250)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3946a8c5)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x117e2826c)) (leaf 0x1be36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 3 5 (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 7 7 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xe61ac31823) (leaf 0x13783e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ba36c668cb)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea3cc72875)) (.fork (leaf 0xfe1ec3583b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xe75c738c)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xde19c2782f) (leaf 0x13766727e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xcd593242)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x7a0d40e815)) (.fork (leaf 0x13e2644b893) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x102dfe3fa)) (leaf 0x1be33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1be35c6789f)) (.fork (leaf 0x1d61b435863) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x11d80a)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023fc60881)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x12d82a)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x145683286))) (.fork (.fork (leaf 0xb613425843) (leaf 0xdc5b1360)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xee1cc2b853)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x2bd))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x10e615266)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(prev h 15 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c23746a89d)) (.fork (leaf 0x1ce1dc33827) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xb5563234)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xee5d53a8)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xf61dc39833) (leaf 0x141852))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xd55a3246)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17a2844e895) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x10960b414)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1b43584d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x11f88e)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14224447889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12f82e)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ee1dc39867) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xe25bd24e)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1be35c4f897)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x113e2026a)) (leaf 0x1ae34c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 1 4 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c23746d89d)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xb155b2b4)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1021f43d86d) (leaf 0x1498e2))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xeadce252)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e23a472869)) (.fork (leaf 0xf61dc3a873) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xae12423843) (leaf 0xd159b244)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x105e04262)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1d61ec35863) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x11e88c)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x5b036)) (.fork (leaf 0x15a2744680d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xfadee25c)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x114a27)) (.fork (leaf 0xf21d42a835) (leaf 0x148689288))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdf5b736c)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2023f44087d)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x110e1a432)) (leaf 0x1b235469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 0 3 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 9 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 27 5 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c237c6789f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x125643274))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb956b236)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15224444809) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xae15429813) (leaf 0xf25dd256)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1e61ec39833) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd8daa248)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xba15426845)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1338b6)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d239c53867)) (.fork (leaf 0xe21bc3382f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x120890)) (leaf 0x3642e85b0b416628849032))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x15222414809)) (.fork (leaf 0x13a2644a893) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xffdf83ee)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfa1ec3985b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x128820)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x17a2ec5a8b3)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x13683c)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1ce1a433863) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ba36c6a8d3)) (leaf 0x3482d0560a814a28842024))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1298a2)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1d239c728c9)) (.fork (leaf 0x10616f) (leaf 0x13866927e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xcf597242)) (leaf 0x17e2dc598a7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x103e003fe)) (leaf 0x1de33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2023846f8a1)) (.fork (leaf 0xf61bc3584b) (leaf 0x13c848))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xc05792f0)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x7)) (.fork (leaf 0x19a2744688b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xf85e925a)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1de3ac738cf)) (.fork (leaf 0xfa1d439855) (leaf 0x146685286))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12681c)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xee1cc33863)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x10fe18268)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x11b806)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x14624c41803) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xf05d9256)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1e61dc39833) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd212423809) (leaf 0x124818)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17a2844e81d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x10a60d418)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1de3a4738a7)) (.fork (leaf 0xe21b42682d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xc758730c)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x14620c11803)) (.fork (leaf 0x1a228448889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xfedf63ea)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021e43b859) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xe35bf37c)) (leaf 0x3783f0600bd1682b04e03c))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee39c5b8a7)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x114e2226a)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 14 5 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1ce19c31847) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xb355f2bc)) (leaf 0x34c398570a814e28843026))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1021fc3d83f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc214427811) (leaf 0xecdd2254)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1de3b47586b)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x123816)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x7a0d416825)) (.fork (leaf 0x1722644b889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x107607262)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1d61ac2582b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xc3d802fe)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x2102202402803004)) (.fork (leaf 0x19e27c4888f) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xfbdf03de)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xf21dc33857) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xe05b9370)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1be33c4f88f)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x111e1c436)) (leaf 0x1ba3544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(prev h 0 7 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 27 7 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be36c6789f)) (.fork (leaf 0x1d21e434867) (leaf 0x126e46274))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xbc5712e0)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1922a444809) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xb615429813) (leaf 0xf45e1258)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xdb5af24a)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xba16c2684b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x2b5))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x10d613266)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13f84e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xcb58f240)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x13a2340e80d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x101dfc260)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x14785e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe65c5388)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da394668c5)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11762744c)) (leaf 0x1ba36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 7 6 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xd219c31847) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1be36c678cb)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1f23d4728b5)) (.fork (leaf 0xf61cc3585b) (leaf 0x148860))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xe7dc838e)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfe1bc2782f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xce595242)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x13a2540e815)) (.fork (leaf 0x16e27c4c897) (leaf 0x1528f4))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1035ff3fc)) (leaf 0x1de37c6788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe37c6789f)) (.fork (leaf 0xde1ac3184b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xbf57723a)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x5)) (.fork (leaf 0x15a2444688b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xf75e725a)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e23bc738cf)) (.fork (leaf 0xf21d439855) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdcdb2362)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x20238440861)) (.fork (leaf 0x1be2844f897) (leaf 0x63e))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x134838)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(prev h 15 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 20 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xb6565234)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x14622c41803) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12b826)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xee1cc31833) (leaf 0x13de74282))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd5da4346)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2844e88d) (leaf 0x15687c))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x109e0c416)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xda1ac2682d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xc6d8623e)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x11620c05803)) (.fork (leaf 0x1a224447889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfe5f525e)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e634c59873)) (.fork (leaf 0x1ee1dc33857) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xe2dbe37a)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1da394568a5)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x11462126a)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 1 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 28 5 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ce1dc33863) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xb255d2b8)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12a824)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d239464869)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xd259d338)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1422741081d)) (.fork (leaf 0x13225c4a889) (leaf 0x1548f8))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x106605262)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xc357f23c)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x73066)) (.fork (leaf 0x13e2444788b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xfb5ef3dc)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023c4778d1)) (.fork (leaf 0xf21dc39867) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xdfdb836e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x17a2b44e88d)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11161b434)) (leaf 0x1ea35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 0 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 24 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 27 6 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1d21c434867) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xba56d236)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15226444809) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12c8a8)) (leaf 0x38c3986b0c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1e61cc31833) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd9dac248)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xee19c2b847)) (.fork (leaf 0x1ba2744681d) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10ce12266)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1de39c53867)) (.fork (leaf 0xde1ac3384f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xca58d240)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16a2744a893) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x130830)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1f23d4798e5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe5dc4250)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x17e2ec5b8b3)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x116e2626c)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 7 4 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1c23746d8d5)) (.fork (leaf 0xee1bc33863) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee3cc6b8d3)) (leaf 0x1131a5))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23dc798e7)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe9dcc252)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1d239c72869)) (.fork (leaf 0x1021c428831) (leaf 0x140850))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x122894)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1538f6))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1318b2)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2023846e8d1)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xc157b2f4)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x4e01c)) (.fork (leaf 0x19a2744888d) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf95eb25a)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xea1cc2a835) (leaf 0x144858))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xdedb624c)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023c440871)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x110619430)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(bitC h 17 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xb8569236)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee35c5b877)) (.fork (leaf 0x18628c41803) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xae15429843) (leaf 0xf15db256)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1e61ec39863) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd7da8248)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xf61cc1d833)) (.fork (leaf 0x17a2744a81d) (leaf 0x15787e))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x10ae0e41a)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ee3a473867)) (.fork (leaf 0x1da1b42682d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x10b13f) (leaf 0xc8589310)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x12222408809)) (.fork (leaf 0x1a625c49883) (leaf 0x150870))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xff5f73ec)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14685c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xe45c124e)) (leaf 0x1141bd))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1da3ac568ab)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x11562326a)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 14 7 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ce1dc37867) (leaf 0x139842))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xb4561234)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1021fc3b85f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xc214426849) (leaf 0xeddd4254)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1e61d439863) (leaf 0x13be70280))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xd45a1246)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0xde19c17827)) (.fork (leaf 0x1722844c889) (leaf 0x1558fa))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x108e0a264)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xe21b43584d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xc4d82302)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x2402803004003004)) (.fork (leaf 0x19e27c4780f) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xfcdf225c)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee3d479873)) (.fork (leaf 0xfe1dc39857) (leaf 0x14585a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xe0dba372)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1ba3544e895)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1358ba)) (leaf 0x1ee3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 1 2 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 17 5 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1d21a433829) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xbd5732e4)) (leaf 0x1121ab))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x15623445883) (leaf 0x14c868))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf55e3258)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1438d6))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdbdb035e)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xb215c2a853)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x2b9))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x10de14266)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1bc3384f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x121812)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1aa2744c895) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1025fd3f8)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xe6dc638a)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1de39c678c7)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11862926c)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 3 6 (by decide))⟩,(bitC h 20 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd2c7774f95929e3e3c1e78eef1f270a2c1794f9186760cdc7774f8f929e0f3c7c6c07b01ad3e2e4a783cf010e035a7c4c341067e3bba7a4c7af1e913e1e18783151de53e166db8dc69e7b3cf46154f839e7a30a27c0cf3d184d3dfe79e8c249efb3cf46114e939d262d027bdce93167d3de67498b3c9eef3a4c59d4f759d262ce278fcf1f16653dce78f8b309ee33c7c5974f6f9e3e2cb27b6cf1f16553c8e7918b149ed73c8c5894f699e462c427b3cf23161d3d967918b0c9ec73cc45824f219e422ad27b0cf2115653d7e7908ab09ebb3c845574f2d9e5a2a52793cf2715093d6e7938a829e533ca453b4f1d9e5229d278cca671e323c7452c4f599e3229527abc94d0e6d3d564a6861a9ea725243054f519006281c4034f4f92ae247c7a6c73310f53d2e3e28f49906a20027a3c94f007a035a7a2c3471ddd3d0e2f485eb12c93d0638c888b10c53cfe61e8735187d3cf660f8efd18413cee0d089509e73252c78d81389e6f01ec0394f3585e637cc17d4f13951a02245474f158b2a254a791cb091df62c2a78fcb2716523c6e4a8813712a6185c4ab4f17962e267458c4f2596862d14795c16d12a13a4e59a8f03166d3cce57a8af31596265c5664f3195723cc47978f2115de3ccc5528ab5158a3cc47908f2d15de3ccc5788ad915b62b2c5668ac115663a4c5514f3395c22a6c4c68a9c9e633cc47998f21156e3cbc5548f2b15323c9c5458f251e2e3c6c78f8f231e2a3c4c6e28dc314353c4e7898a289e2b3c5451b4f239e46290278fcf1f149d3c6e78d8a5e9e2f3c5c5374f259e4a29f2799cab915913cc67908f2f1e5a2b7456f8acb159a2ae45628ab5154e3a4e54a8a8d130e2a3a78ccf1914863bdc5224f199e32291a790caab1e022ab2797cf2d1e562a5a796cf2d1e5e3c8478e8f1914d229ac5318a5714b2294c5238e9314893cbe7948a789e5b3c9c5434f2b9e563ca47928a7a9e573c9c5444f2994e23bfc5394f2794fe3be45404f259e2e3c845364f179e363c5c52e4f1b9e3e3c6c5264f1f9e463c7c51f4f239e463c946e18dc114313c967898a269e473c5451a4f219e2e3c7452d4f179e363c5c5254f1b9e3e3c6c51e4f1f9e3e3c846e08dbf142d3c867898a249e3f3c545194f1d9e2e3c645244f179e363c5c51d4f1b9e363c746df8dbd14293c767898a229e373c545184f199e2e28e478c8f1b1b7636e45084f1b9e26287a78ccf1514593c5e78b8f191b7a36ec5094f199e26288278bca2f1e2b252c5154f13928e2872788c00913aa002a787c00913a6002a786c00913a2002a785c009139e002a784c009138e002a783c0091362002a782c00512ea001a781c00512e6001a780c00512e2001a77fc00512de001a77ec00112da000a77dc00112d6000a77cc00112d2000a77bc00112ce000a77ac94d12922582779c94b128e257a778c949129a2572777c9471296256a776c00b128a0022775c00b12860022774c93f00153b9e49d800a9dcb24d40054ee39266002a770c8d900153b7e46b800a9dbb23540054edb90a2002a76cc84f00153b5e426800a9dab212c0054ed38e8a001a768c743000d3b3e3a080069d9b1cfc0034ecb8e7a001a764c73b000d3b1e38580029d8b1c240014ec38e0e000a760c70300153afe380800a9d7b189c0034ebb8c4a001a75cc623000d3ade31080069d6b187c0034eb38bf2000a758c5f700053abe2cf80069d5b16740034eab8b36001a754c599000d3a9e2cb80069d4b15bc0014ea38ad6001a750c569000d3a7e2b380069d3b15940034e9b8ac6001a74cc561000d3a5e2a080029d2b14fc0014e938a7a000a748c0070a760012747c0070a720012746c0070a6e0012745c0070a6a0012744c0070a660012743c0070a620012742c0030a5e0002741c0030a5a0002740c0030a56000273fc0030a52000273ec0030a4e000273dc0030a4a000273cc521001139de28f80089ceb14740044e738a360022738c519001139be28a80089cdb144c0044e6b89da0022734c4eb0011399e24780089ccb12340044e6387e60022730c3f10011397e1f780089cbb0adc0024e5b856a001272cc2b30009395e15880049cab0abc0024e53855a0012728c2ab0009393e15480049c9b0a9c0024e4b854a0012724c2830001391e14080009c8b09fc0004e4384fa0002720c27b000138fe13c80089c7b09dc0044e3b84ea002271cc273001138de0a780049c6b05340024e3382960012718c149000938be0a380049c5b05140024e2b82860012714c1410009389e09f80049c4b04f40024e2382420002710c11f0001387e08e80009c3b046c0004e1b8232000270cc0a30009385e05080049c2b027c0024e13813a0012708c09b0009383e04c80049c1b025c0024e0b812a0012704c0930009381e04880049c0b01c40004e0380de0002700c06d000137fe03580009bfb01a40004dfb80ce00026fcc063000937de03080049beb017c0024df380ba00126f8c05b000937be02c80049bdb015c0024deb80aa00126f4c0530009379e02880049bcb00a40004de3804e00026f0c0250001377e0028023000d37760028021000d376e002801f000d3766002801d000d375e002801b000d37560028019000d374e00080170005374600080150005373e00080130005373600080110005372e000800f00053726000800d0005) (ReplayFast.packedGroup 6 0x44fe05f80bb1ddd44f64008a03100d44ee1968fc306d144e641d87490f2544de78885030a4544d64a780ad02060362899cdf71de544c64548a05114543ae8758a649e5b3cb46c5512f9e5a3622793cf2715d53c4e7898a90a1a3434454f512d836a2542895c8c3115144a601c8df905e9449e06181c9223d449645788b32001448e6b288cd1acd448664783171921447e77c833b219944765e386a71791446e5e386a91791394e1798e5305e9446660290f71805445e64787a11921445678a91138d22254a888c94f01ae263c06a510f854210c270ece1d1c363cea886c3fb221722dc85c51099f86441e19683bd06cd4416060850b047d440e0d48950a20323f447c8964a1ff253c06f897901b543f64aa8161048e08ea7e6c9530b263f3287dc47d02ae117287cc62d0c6a3bc287bc6ff12a543d64aa824d20a143ce4aa824d046a43c60ea81d31ddd3c662c985caa04f409c4ac4f3182c241427b1c12d04aa062a7b0c6370c723bc2790c42b12ad3c8e77b85429e3f1eec3db8ef09d270e241c289629e2f20145058800a1db43b478b8e931e3e3dac5928f231e422ae47b08ac11ec63ccc56a4f219ec63ccc7908ad915da3cc45834f179e4a2d3a876cb6116be43b478b8b50a1db3dac5908f731ef63ca67928b4c9ed73dac7948f2715da43b47908ada9e532c0c7938ae915c22c0457a899915e53c9e8768ad7157243be7af8abca1db3d7c7b08ac29ebf3d7c87690ef1e4e3ca48758f18a1df3c4c54950eda1a22a82875ca610abe298a874cc111e0e304a873cc4b1e0a3132872cc590ed2316a871ccfb109233f2870cd5b08de3572796cd872132361286fcda71e1e36a2797cdaf1e2236c2790cf61158e3c848688f2f15493d867b090df1e263cb286fd0d115453c965a18f2512aa18ec5a24f3f987e3cfc4ab82a3187943767ed8ef10eb2200286dc95108f2435c7e190d9826606b40d450d792a206c40228fc0a1ab2f1c10b8bc8a1a725647ff8fdb11d1434654d8f151539433e6448c9b193a323c6488c83137a31ea866c07d00e5432e197828b06cd43264ac88f111e61f3c7ff50c792a2068471381a4a18b3bd47808ef2a1872564480865511e1430614d82cf050942fe35186a11f6942f63d58964a1771e343ca855b216e3bd43d28964a16f1e8c85b50b99152282445250b78f523bd285ac5490a8542ce4a985870b9a3abc34b50b19a7e10dc6a050af90c627f443250ada1561ad47f650ab8d6e1aec7da50a986560c8c77950a788de3cd2852c03906560bd27a2c3431e89428e70c8e1303fd428625f8958a13f256448f88e89c9f0de4727837ea13b0584233818ca1373cac3198954a133240c2688958a12f173c75490958bb63bd2849cf9d006e0362848c45f08c6258a847c6d90dba253c01d80d8a11b17044a7508b82ae422609581ad0321421e7ce8ef3006e0382773c75b0ec23bc2760cedb1d823b9c4b25085815e02cc777508388061004777508188c211944b14ea98b9e3aa42e5507f9f0e0bd283ec08501ad41ee69f888f1a8141e677f81c51cca019283bc95504ca41d60a98fc4a0e710c44cf842aa0e320b441c8964a0df1f44400506d8be617d44b24fdb8fa23f6a835c74f1de141a68148882a0cf1f3c3a78802a0cb1f44401506392aa1bdc33386cca0c31b7c364505f8fee1fcc77a50099196402282ecb7d1725416e41d880c9fbb254c3098fdca0b3161c34b504d92ae1854826505793b6175282ac7311de140064899000a0a715cc7f1502f903e40ba828c23512a9413e4a88ff7133e3f02826c9571242412e43e89ff1101412631590478c0217ea822cd6f1e1635c2819c81f2065410e667838d19a13fc636f8ff0a0830cc425e503f995a32ea81ecd071e123422816cd91205940ee1fb84b8a073270426050378d36254a81ac9570e5e4092819c7491fe540c63668954a05f1d244025011a022366a816d0111b3140ae444888712c940a648c890f12c9409e26189ad0971409643f8956a047255411b89ab1fc940864a8841d0826069a80fc6a10d3540762d185d0a037246437d8940a03316942e85017899e12fa80ac91712c9404e4a8847d1f8140466ca8f0d1b2d403e40f883f2009403640f8ff2a017143440f87491fe5402645d874b1155401e338866f1de140163a988049ff31f347fc50038b521742800c91d12c93ffe336866b1de13ff62dd894e9ff718c44544ff98f963bc27fbc1ab12a13fd64a9869b13f21a4a7f9c83b10093fc64aa86e91fdf072c11a4fed8f361e744b24feb8e6a255a7f4c71b11fe217a7f3c23712a93f9611989549fc71f4433685709fc310b44db842e9fbf254c3338fdd92421a427edc7cf1de13f6633389589faf3c342774fd592aa099411e4fd3847a25527e8c4bd12b13f3e16082bb1ddd3e861658fa09f9b254c49186909f9724144754fc98c2a3bc27e3cefb0bfe18b42fd4fc5847a26bc11b4fc387160e1c7794fc1834a25427dfcf1111a224644a04fbd8d663ed27ddc78f13fe1e4a7dcc8f112b13ede4a780850492036a7dac79f0f323bd27d9c76311961e327d8c91f12b13ebe2df894e9f5b24bc4a94fa78fd63e9a7d5c817101e25927d4c34f06a23bba7d3c7ed1de93e962e1894e9f473e3c7ca8fa1858a3bba7cfc4e30d2d3e7607f81011de53e6e3d887b51de13e6625c8f97869a)) (q (ReplayFast.packedGroup 6 0x329a921d0e518fd49066358c7ea1cf31ac64250e9a1d2439a91fcbcd17c548f65e68be8a47747bc5db51f197422eda8fccba117793d967b28b929e4b3c945b74f7d96aa2dba7bccf2516d13dfe5aa8b68a2333cfc88c8c949e7f439479f8c80a1cb43947bf8f791efa30d2872d0e518d93dfe8fb8f7f23f22fea8fbd1f523ee2f928fad1f323ea2f3a8f9d1ef23e62ee28f7d1ef23e22e8a8f7cf6523de2e527b2cf6d1eca2dfa7b6cf251eda2daa79bcef91b9e3e2479b4f259eea3c945ab50939bb2375c4a780ad212548e66e58dc91dee012c7e7802aa18b0cac3d387ad0646431291bc7cd0aee3be4330858f0ae1414e77c858520a5412677d866f209148d6469860ea46724c43064f2d92721ce286fc9390c394386138826e9ebf13a409d4f6b9ed63d7a868cf6b15ca43448708afa9eeb3dac7ba90df15cd41168228f2ca3f747ec79651ffa08a47fa918d1fb23fd48be69e8d4ca45b34ec6a6522b9a7a352a914cd3b1a95489e68d8d2aa44b346c694522399d63c72910cccd19b9487e6658cdca43b333466d521b9996336a90cccad1979485e6458c9ea42b323464f521399163282908cc8d1941483e7b38c769e7b2fbc79e520d97e23cf2905cbc317b148265e28bdaa40f2e6c5d650eda1da2e2a902d0ed17113d7e5728f749ed73dac7af8abe9ed72aec5694f859b3e3e127b4cd9d1f093dce6cf8da29ef736746d15203a4062dca794d20316e143b690190ed16e93dde7bb8b58a407480c7948f7b1ee63da47b58b22a4073ddc5ae52019eee2d6a7c2cda11f0940466c990109e5b360c79651ff9b023cb2897cd7f225d47f66be912ea08b356482251fb9aae4112875cd5521d5438e6a990ea9eb335447ac4f1d99f23c727adccf71eb540f667a903d21c6340281ed03d1a19446663e8f3fa1ca31a27b3cc3b1ecd3dbe61c8f6e9ee330dc7b850e798663de2872cf7d21ca439c6188f3f1881439e8738c4ea1cb439462e4f3d98023cf27c1cbff1f053e065fe8f80a1d32fe47bf4f7da3f23df48748bf72232301a874d0e9182947e65f091f7979647d65da91f3973e47c65c891ef96f63d965b38f6d9e4a2d4a7bacaf921a13c968708f251eea3db458d8af71ec93c967928b46a1c32b8c86fcabb159d3d765298f5c9e5f29447ae4f859f0a3cbc86f8dac9e5f3cbc6da4f859f0a438486f8daaa1c33cbc6d95045a08a35b48708d62a08b41146bb50eba1d635ac8708d60a1d741146ba4f599eb235a48708d5e9eb341146b94f1d9e3a438c6824f1da07a34427adcf5b21c6340a7add03d1a1d3c4e78990e319fd3c4e81e8d0a9ecf3d9c7898f3f18913c4e8738c569ecf43946324f6f9ede3d9c79f8c469ecf439c62a4f6fa1ca318a7b8cf711ede3cfc6224f6fa1ce314a7b8d0e518c13de67bc8f711e7e310a7b8d0e718a13de68728c5e9e7b3cf47bc9119181d3de68748c1c9f073e0c7bc911918193de68748c1a9f033e047bc911918153de68748c189eff3dfc7bc911918113de68748c169eef3ddc7bc8f69163e3dc27bbcf25169543468688f771ede3d9c58e50d19e4a2d227aecf5d21a23c4c7ad8f1d1eb243aa85ec553007a253a85bc6030cbe458a85dc69f0d461a9435090bb0e523bd42ad878f216e42f283fc17502ee38cc83f4f9992b213847cc51ed9dfa1d64397870ca3d725540b090f4a3d3255c342868310f5479e77c807900e5443e4ab84e1221d430677e90c0a3cb1b1c4aa50b59dee42d2823cefb208d478e77c807b066601ca8f0cefb02ca04d40914f119e2225028efcef90ae13f8e77c8fe2a0373c4480d51dd9e2225028edc50d1151476616382cd1e95475e87b826ca3ab256448088eaa3a70dfc4db8380a19b02e477c808f0666072486651d19c12385c1be51cf8706262c1be51cd929e16f44ef8fa4a397255482889a5047147261e18f0f08c613dc28b51c7831a266c0c751c592b213044e284bca387256426189af0979470678080a4a37f13044ac51bd897225628ddc4c312b146e62138956a36f1a644a951b58d2a254a8d9c69712a546c63498952a35f3c1c38251ad9dfa1c328d5cf0b11b546a64418956a34f21f44ab4f0d9e1a24da8d2cf050e8d468e43d8956a34322044ab519f9e1e145a8cec0db129d466e2dd894ea33316f44a751978d9a25528cac6c912a9464e78085a09f7f20e47df4f559e363d528c8cefd0509463e77f856ca31b3c24429518b9df6048a8c4cf0907e9461e7818628a30b3be4039518381aa253a8c0c0df129d45fe06b894ea2fb03644a7517b81ba253a8bccef7005545de0d38950a2eb3c1415c51738852255a8b8c43112ad45be2178956a2db10b44ab516b9e1612428b4c1a312a1459e77f8064a2cb3c6c4a68618a2c73bec2fd51619e1e24f28afc8ed12b145764788958a2b73c444a0515991d225628abc6cf12a945564798958a2a723bc4ac515191d625628a7c4bb12b1453611c8954a29708ec4aa4fc59f8a25528a4cef90ae1451e3658954a1df1b1c4aa4f279e22148a7b4cf691e4e2bf457f8af515e63ccc8778f2715fa2bcc2f08af4a1df253c0828ae115ca2b4455c90ee9e4f3c9c8a391491e4e2ae48778ad315763d748688f131eb63c748758f5914a225ec52951499e4e2b345688ab921dd451e5658ad1157243ba8a2cccf20be33428a1c8191ea1450616782d31ddd) (q (ReplayFast.packedGroup 6 0x50468b489a71fed431664790c51921503e018917ea81b2f1c10a8bc8a8170c5401b82f8a8130b0c1648eeea80f2564333892322b150163338952a807255412491caa8032bd42f08af29e6732bc8218f32a7ff4a8482553fd825a182410253fb92aa199c4aa90630dee27b436353f9a54221929fbcd471a9241ec6978d32a7eb34fc9dd8d40a7e73cbc98e8b651ec94fc6188831312c54fbe41a880ca7db253c8be898322f54fae2ab85471e454fa64a7803b079e41f29f3d01123fa40b49e753e5a36227c488953e38a1643ba9f0cf6111454f7e45d9326a7bb1a8c2c391b4a7b702dc124850b23954f66447843f12ad4f5e1ef832d06f14f5645a88aaa7a704a41024f5d8dbe02144a750ed8e2a217a902d31d240a43b49b18b62a1db3ca4876531d962e04b458c5123a246255c98e89509e5f3cbc01f8f5ca7a333c41e88ceea79f36947c253cd8b1a45229e5c955015609949a453c992b224847dc53c782c211dc22e53c5929e02cc126802f22fd4f0e4ab82a1278311dc8dc53bf82be4e729decea50b954eee44c88971de94ee61e483d312c54ede0b5816d11494ed61ec83b6a167254c2c390b3222615747e453b387a20f04401507792aa02ac83b53b19e2a164c1be53af924223d29d6c849106e0e0a9d5c48508f222aa9d4c299070e473a9d3caf5020a2bca9d2c3c1076d4e8e389885ea7430a841ef83829f8f3bc430a8fc6a61f4c3c4a9539f80964e7601791789d37174474d85caa2a725644919152a737248c2738382a613253c2ed854f26124e664ee9198a623254c2c39310a72f17742ef8964a6134c244a753959dea156c84b53938bb2161c2e85391805a010c8bc538f88f211728efc58d23bd3c4648e8f10a71b1ccc442538b92aa05ac1329022a7130a748c85387806645e29c2c5930b954e0e3978ef0a65f022c99753818bca178c4b2537f92aa09340b08fe6a6fb46e48b782991c6a3bca992cca91972331c992537b92a6248497453798b261a729bbc91b1e214dd638791aca6e72ddc0e08b78a1a32f1c3558bc89e6732cc82cccc319a942fe4a98fb5217e41627b5cf6b1e6643429b8c08124d94dbe77f8fc2a6db0b24161934aa6d731bc641536996ee19245bc53679a7e22646a05365a33a37bc8bf536396ee06d45bc5361999e0e4c668535f9a4234ca9aec6af1de94d6e7bd8f68a6b32e745d25357978e1abc5e45355821e3bca75ad1b31d6a444a788c8cf1e214d4e45d88a4a6a300bc9a5534f853e46e29a6c48512a14d2e0e381c91ddd4d264aa824d02a63f9a7e6c9230b263f3475a91b2a68f21242ad8fbaa64b488492b922319ce48947ad9324a68b3c541bc53338d3e4cca99dd33b12ad4ba64a986a125d14d0e01a8ef2a6832bd4579933f821a044c779533da2c63bc299dc29f20e54ce60df916aa66f3bd47d393358e4e1fa2999c6a512c94cc66638cd8a65f01d48c2532d985a0a3c617532b92aa09940b58fe4a65301349465327a1f22292992d2291a324c6c69293239a6e351a990c73311961e5298fc3991de54c766b284851acd4c6e91890e3202247f47bd902d1ed141de4aa824d20ed4c66396871323594c5e3518ef4a62b099c4b15313974a2eea988c6a323654c3e351858b23654c362bb91489d73217c75c8866a29b25547f289a322994c2e75e8eb7236d4c262a785db21194c1e45a92faa60b17642c485d0a60725640e59301899e453a97fc58f22914bf64aa824504c23f1297dd2a1255d4a9e9538952a5f302c405a8eeea5ef204c410902aa5eb231445788aaa5e71c5c8f652f188ce4bbe01d82f2a5db02c405a9272a5d713842739158a5d3184c8db52e7919e456a972cf15011e172a971c2a30fce0de2970c8c525bf22c445552dd929e00d4089917ca5b7394c96cd26d03194b5e87789ed232d4b560e881cf24b94b4e2a58f22a5a309641239196a59f057477752cd8e221c8c8d652cb87c602b41db504ba096255a964c62f0c563bc2963c54d1e454b16017907ca58704a4960c13523154afe4a780b124f94af6094815123154aee7818fc2a573253c36c85d90afa207c7d75269a27e49a295bceab1d5e174295ac62b208d4ace4a7857f0bb23eba80fc9530c26407a958cef51f6a1ca43ca52af90ce219438c86071de93b364328ecd10bd4ab638991aca5571b5c954c6310da14a9e2c386a3254b40dc4f591b2a54706dc0de8fc2a543222c4468ef4a53f0fdc94ec90122a14a5624f9294a53706c401c91c6a53326241b25297899e4a5684c9150a52718c445b88aca5231c548f6507d929e095483e528f85164642946c02f016a05548bc528b853e4642944ce211c3e46f2943c959099e42843348952a50b256426781d121414a0e267807d06bd4a06368927f8dee254a93ec94f04aa01e48bf527b8de61b4c8cb5279835a06c47e1527782a605648775275849a097c8cb527387fe0ff47775271831226840c5526f832649b60d681b11de549ae060926987c60eda933c76f0ee6217a839d07312ad499612c824720c5442e318910aa4c70954094818aa4c3256447f9150a4bf00c40b79178a4bb0b5416b8eeea4b71cb48d652598ece200292bd04319b149564a79181130a45f2929c94f021a4946040919ca49f347c69a524d9a3e34c2789cd1519e63c4a925ccd319c149266588cc4a48f32c466052459926) (ReplayFast.packedGroup 6 0x55de7328962aaeb0fe41fd8eeeaae7196c8a8557192b2420c8a754159ffe5052ab7c3f712ad4e261fc9388aadb339c7ad556b809a45e2ab4c46d233d559e125824112c555960628eeea17b154485e82f2aac702dc07055618c06458aaafc95711161cac8d3555d8f621cc4a8a555b92b2142c850549d920a5272aacc2490401527632a949caaaf142c40055558a8a3c8aaa9c3e5076d554606191849f8f3a0473e86511f8d553e05c80bd1ddd488e9119224aa9b319c637551b815205549ce5513aa26546c4b1554b9eda3d9482e936316c555260948f88aa8f206440355459c0e382c10050ff929e01fc87f55438ece1d94a96554191964a4aa9fccd52a7b50cc671903caa771b7ca90553991263502a9bcb7703862de2a9ace131c320802707ce0f1c2a0802a99c94f1f5e275c84655318c621b7ca9686d0aa5f1bdc368552d8cca198c778552b9bba376c9a09401129d54a61478862a79f34746908d39245e48c480893cf205a47f49fbd3f721c5549e3ae883b100154964849160aa47255412c9521a28e27dc8ca551f8eba2002a8ec28f2359546e6478329192154663c48c7aaa2f1c448d655158e2a46b2a89cc91064e323aa88c2e9191d3c4e64789bd1921492e9258f12aa1f258c23a81b31f8154363b28f60a0d71d5483551bf92b2453c4e191bea96325440b594b0aa17255437886d5232d542641d85caaa0f18dc45155059076540e40c880caa031ccc7d954ff832625f40c854fd8b0e254aa7dd4db1de21d94400530d8ca6164498653a7a74e2ae47b58ae1280202ac5658f74a74f253c5668ab9274d3d364658f4ca9f315dc32994d8a9ef056c0af8eeea33b46744a754f58c1222dc42f54f39cb23bcaa78c1fd1c22080aa77c953176244745dd8bd0a94b255c23c916d136e5292a76c0c324b953ae4a78acd274d53a66a390e2a1b343644a854e7806a06c40ca54e58eca46b2a71c94f007609548c154e18672537e26784c49ca346e4728916ea9bb253c1e0894f016a4b12a6dc7c30f8e3bc2a6cc7c70b22452288dcbc71792446c3588964a9af0cfc14582bb27114fe648093f8a9ab03b492a54d397ae2ec45dd54d1a29626447f254cf880a101c1bc54cd87f24a2aa65ceef210a45e2a64c5491e45434686893571de9531e21d8962a98b1ee4a61c819100553060948194a8432f1ca108bc8a97f09340c654bd85ee26cc17a54bb811e4612a5cc0a701523bba894ce5322523bcaa5bd4311a4952d615091cea9671b5c36e815d291952c623e8f3aa95f1b6c45f9160a95b0214a5054ab851a3bcaa54c8ff2929529e4d98362a94b255c23c916ea94710f44478956a583059c96054a187a220541b1549f8cce527649188f4a9373fac8e7549986fe26d41be549786ce26141b05495879e02141b14f099e122592a44ce7f1cf652244aa54938dee444aa48c3d11005523e36c8581233552362339480a9174eec77f8ef2a9131b5c9649194a90f196c48288f4a90b21844f38866a907199c49088f4a90300ec0c5547f826a46e2a3ec731235951ee48088f4a8f33d2c41a875f21b951de4a8917712fe440aa3ac12904aa07f2a39c81f100551c61e792f0a8df1d3c956517b929e00dc1e7917aa4b3200492c8765200d51b61e7835ea8d700dc77953a3a7463bc28d2c891234951a648f88f4a8cf465c87b8ff6a06340c487b8fc0a8cb0d8c1b3807d05163bba851d0a328c7020c1b1546198f6325c64c911718ce4902a2fc92122b151768bf8e0f22f94dfe4aa850d016e4dfa94cc32f05164a6486550958bb24252a2dc9511f8604cc88192a303723a4aa2cc18b1c5a0632a2bc95912424322a2ac5cf13c2174aa29c74928a3207c402544f83fa38bc100544d851a0beaa25c1270262462aa24c32f053e4a3aa23ce5d1de551163ae9324a887385470781faa88300cca1ec15f031550fe4ac943f080650f4841543f92b2133c8df91bb039e3e22a1ecf8925094e9e7b58f75274e2b82a1dc55d258d50e61ae89bf06bd43961988f77899e0d7a992c83b10014f464a88133035a45da891d12327a2344c64e8cab192e4c9298ed31d16ca25445a893631eee2db45c0531ba2464c6a8fdd12323f5488e9e892229e27344c9e88f129eb3448c7ac503da7a240f2900d31d240143a699690e89e5f4c749968f2f21ca32127b8d32d1ee147d698e8f2f23ea2fa27b7d32d1edd483e996920e9e534c747945437a63a3dda792cf2f263a3c92901d31d24053cfe98e932d1e5e3cfa921cf2f263a4cb4921523ba63a3cbc91d51f3a63a3cbc8f951199e5e4c749969119194d3de6797931d1ef147de98e8f2f23ed50d6797931d23ea2f8a7b2d31d1e5e3d927b6d31d1e5e3db27bad31d1e5e3dd27b5d31d1e5e3daa8f7d31d1e5e47bc5de5207a40a481a918d123246141168919044a3ff448c8ff50eba24643aa871d12321c5489e6899226a44b344c9124f5ba7a23d6a78ed3d119da3c72a19cd131a2d50c66898d18a85f20a48b0542d8fa22002a15ceef1e8a0a7c1bc4df1831637c40c8542982ca05a47775427929e0f149b2542592aa452c4ca8fd2a84722bc4598964a8431af435c8ef4a83f255c77a92a10e524092a0ed3f12312258aa0dc24d02c2062a7f5c2a31fd546768bd8977233950663df87c11de1505e23c81351e755056490915f91fe457aa09ce551de5)))) (q (q (ReplayFast.packedGroup 6 0x139c6c754d39782534aae0d0f7044e465a951d2a32b823a4ab5fcfaf13b23e92b5ecf15011a1752b5dc21504223bcab5cc15912a15ade5c68b8f2d6b07344aa866912a547ae4aa850d23d55ace01c831529795ac6a5b8d36ad5f1d643af8ef0ad5b00fc17956aba46a19d2967c163259d5aa692096a7a47e43a2b52d24724955a8e7e1833106d15a864a78081079e4672b4fc12b03295a7657a8af30be217bc4b254eb9de2536c8d64f6d95722b84a008f6c9eeb2ae47ba94eaad373c7c4015699a866321ab4bc7510eae3bc2b4ac6570cb23bc2b49cf8704164fc27bad4011ee95a462c987e8ad1f55941ef9640a1470cc4267808321460e2c4d98360ad1b142caea547f92ae49cc150947ead1749cc8f051638c6e458ab44d02514024682b43c12d10bd5a164aa824712aa072c7985683820e0c948c45533a11a3ebca99803f04b2062aa1ec02f28795a064a781012c8d59fe1c5808d23a559f664790a9192159ee7c08bd117cd59e61978eeeacef0cc4b35567592aa072c28595aeace754f4690567186f226fc1bd5663acc64562b37c0331ddd59b6799953cacd73f0c9d4837f011a3bcab34c35f1c260d9a7c0d6111f0143a6b0890e89f0758447c1520dac22483279ed6111e793cfeb088f3ea48758449215119ac224462b33c0b72bc959961d483ad06f1598e4fa9154acc323dc9cb565f9de63f0c1468364acbb207c406565ba1324552b2cc32f05264642b2bc3d10eba3fcab2ac8cb1155594e7138e250321594605b894eac9f1a3434785d0ac9b02fc0249178a6e30d9c1b1828d26e1592e26384cb2bed38ae4ab82a1221e38ac8dc5637851e219c84c9636ac93132c8cf5647929e00d492a4e019c0238141bc5645870638341bc564389c2139c8ae5641877a0cb41db563f865a0cd47a84fcb92b21ee47e5563d92b21f148ac541b8076506ab1dc6d90da158e60e8834d011e479a9accbd529a644749ac563783961312b1ad099120207f2b19d4a327b23bcab18cb770c9a2de2b17cc8f0f5a3242a45d3d9291558b6266919eac5720543a4880aac533c1477a548ba946522ab13ce0f21fd589603f80e0a783255c9e084772c4738ac8b853c1a782255ab10c24729e1587e3b395beac3b253c07f90feac3718548b156199ec225544a8824723954ebe32a93aeac2f583422088a89e931d747a45615866a4562b09d5c712b158465fa825917e5480e9018b6516d9583e6528335194558369a688cb12ad582e84c88ff06c558262f385ed1de9581e84c849722b9379e6f38192ac0b0f04a485603a1ee49fc81156018aba3bc2affc5931d3557f640a83d1294239541af4f8d929e3bbc97c8f8cabf70a548c8539f82c64e7a888c94f079e00ec88855f990c227ec43255f7836606bc4b155f58af24522af9c8ab13de228aaf8c50d02d608faaf7cb511efa2e045c1936316c63dfaa61cf1f298557b6493915aabd7248432a890111e957a64aa824726964142af3c92d09c2468aaf2cfdb1001578e37b85d0abc343dc8d952a98dee4aa2aefcf610dee1b42aeec9550492421482855db807e3c8aaecc08503f942d673f90b4abaf1a2c8d155d592aa092405b9050aba75064a8a55d1929e15fc2ec908cab9f0fe41fd9564ab9b210c9c255cb8406262410255c99f8656e2ae3c7b92b5957160418ef2ab872554060938aab8306e40df8fc2ab7f1f1441b8800a16b43e485a55bd848e422aaddcbc704222f22adcc36513120d9aadbd043195e439c64e8cab196e331c66c956d296e34dc6a391ff20224d6c81691fd21d6350c6998d212a7a3ccc6548c9722425182adac4d5233d56ce42488371f86474aad8c7650ece3ffaad7c95520a2264c8a555ad91fe566aad5c6f721dd4c9e45b9326ab53241c7865209a4122ec45df55a79202217aad2c335065a44f2ad1c8150f722032ad0c7671149567e124959d839608fa772c85f1dca218aacdc95922a227e48aa4f67816e4652913cae115723daa7b8cea31d3e174a95dd2fb254242644f4890d10c63d0438e8ef525760d9aa18d02b12ca241c4304f1d9e3a50c2912cf1d24493e067c08f709e533ca45c25203a4062e1aa18d431244d4cb6a188d26a07b40f46698ce49edf3dbc9968f6718f156667b78c74a8673dbc639503da07a50ca7adcce91eb555960619564a6fb4df44ab52818cba18c436b9280aa2f1c94a8b55979d0a3b9c14791acab2b25640e6945ea7ff4ffc4ab55938cb618c436b86d0a06b1cbc81a89eb2351521e3dc9486a93b1ecca4e4f4d9e9a255aa4ad099292952a684c94a8a7bb4f744a9539f81524e7aa0bc167282d457e8af89589f9b3f344a9534787be4d1a98cc7512631564637985dd0b9d4b8e27392e2a4f749ec4aa558f8cb215ec8a452c382a24b0a92fc2cb24bd3ede4a783c11f6d3cde6e48f36a7130b3c9c44fc79d0a3f1aa8dc0492a35535e1fe94d6ab1b0b141fc9448ab171f1c97f546f8f9e51baa63cd3f1a8242c4a6354d1a9a22552960c3fb25815046a088950a77f02cc9df537790824dda96bd2d712a956264ab8e4d1cb610a2ac3c6570bfe18ac8b152918f6e4a42795c1cd1e561b147f25585851e252438f4f7da4023df2ac1d0f70dee3f12ac0c32d07be0a841c04fe38b223f8aabfc819100d4946928894eaafb0cb49d053e5a7ca254aabdc7670eca3bc2abcc91f22a9) (ReplayFast.packedGroup 6 0x1124813841f08fa25644a9892d2e6a13644508e75089e114495e972112a6228431c86371e3e46b295ec955048e072c8a5914f2e2643dc0cf84cd257a55948c88feb2e2a43047da94fd2e595ce6838880cae6f3c0493657359d123a34b9251ada35a3d84b99c57923bd5c86b9087b92e3146b638a872f23595cc67649714ae5f096436f96e0ae5b3a3c74690950baa276c9c9572b978e5aec5e4572993c61752b93d57b106e2032aaac5591ec25554778572592ae4a848d4904b0e52184c77a535b998e5c4466c8cb326b55c8e094918aae43113422496b526015c7e1a29026ae3b24ac7a6571b8c26412a730c2f3238e0f0c0d7895905e60e7c8a791bd099239d4730530192b20ce498057198eba5412b8bc55d28a95c0eb818ef4ae275c4c4aa56f7805a5bda921d24324895bf64ab96fd1de15c563c889db0f295c4e121826122954b4e2ae92d29e5f1e9c77a55b792aa090c7f3c2611fcd583e3d78835101155de344868723454d6e661956d19aa52dca9e8d371a42351c69991ff1a864044875935b23fb47f48164e6185e60bdc7309576a1831124220844f2c1a0ebcab283a32322430417d875d1fd6399441d8963064e1e52aa5c7af106e55fab5bd6b71572552ab60d6c12c1e56da9e7d6c1279d448eb0796c122454fceb5b8ab927e54c6eb60931aa48b583c9225611ad6e2ae4b088f2ea3eb2ae4b5b91f4a433583c90c503fac1e40fa792cab91e49490e55c96b7248548ee55c96b7247547ce55c96b723e53de655c8f78a3ef2ae4b5b91f6a86b2ae4b5b94349ecb2ae4b5b8f649ed72ae47b5505dad6e41728f7d6b7157247ba903d6b7240d4816b5b920517362eba808d6c1202140b6b60902cae23583c654570fad6e2e62b86d6b7172d5c2eb078caaaaa3022c03b9550ae1300fc323818aae0f09440d78190ae0b3d8445656ef8eba5bbab81c7292562276c3c857018dee4254b7fd0570ba15bf630a91a2adf7210cb7cc55d0f193fb64a881ad03293ef64ab892b0e6646a2856d0ad1f7a3fb2b7bc04122f15bd684a85c4a62f1a8498b56f39032200ab78c0332c995bbe40c93eeaddb210c9829394a2330f149784f3fad6e583c55c8f3f248a5b0c88c53e7ad8247fc9f356e1825653fc7198202a4ff08ac93f90eeadbf58cc78093baa8b742640429438a52b256481381cf1f2d3e4e01d9182ac2f04b4430540b97a62e748f85635810a58d28f0c88f025a57e2b6ec3312c295b3e11596cf015e5b748f090851f9e5122977c8b70c622292a4ac46f0319478609491e112a15b3e05980af0456087411792732d9e2564a4a80b3015e49cc4ac8e491c864bbc3e8867122a2498484c8085079e0d7a977ce431c8e3bf405980af24e65b3cb6e8227046208bc7b092ef00761d4c7238e4312b23bf43b390072dce0f3ca0582f308de585c77e90071c8639247c993fd010a0d7c737929528b63872977d6d1114a11bc1e792eea92b421477d8e21292a0214b1a94812dbe2292a40c46f116e5202a4ac9590ece1d947ed900722a20214b1a56ebac6645cab73c9590f7249827c9c4e72c0e0214a1c56dd816e02cc057821d045e20ecb6e92732d9e2564a22875d22161f443e788051ec20f54b6890b908de00ec0c58e21210a391c7c956dd816e20ecb6e822b0462087411796e7288a1d7419a87b90fa21f3c4028f6112a20f549a696eb08de22d445b803b297e516493c81b126e25254b709299210a3bec09a8ef10aba3c8c2db918301020d649be82f121523eeab75c0b70462089c11596e7288a1f443e789511ec220ec3ae88052dba087445296eb210a08c411580b72dce51143e787d11ec21d74ac688a4add70f5477d94171de2157c791803d0b6e02148c156e98c06569ab73c95909c246f419a9526a69b4d3423c88a2adcb20ecb33c75d100956ce1068962a47b48f47c056c990761d7478b56dd816e5b7419a9526adc725644809572adbb02dcb6e96e32dba2564117822712a25b2406580c701560d9414590851df604d4ad9934d08f220ec3ae96670c72228aad9cedd1e76157c86c965f1c1204344a995b328a95b8e4ac87b92a4d5b86a029642adbf1b1431c8fdb22a15b7605980af045608c4939833109c2133c26256db88de2192b6cc55f1e755b5e4dc82f0adab22dc4544e1d866a1ee41b256d1916a2292b65c29f06f95b2611796c92d965b441138edd1c3a3f0ab69c6f70c9e4aaa70ece331c52440a76ecde91bea413ab64d10b2d91564e70b8df729e55b46b6496d1116e18c485c53fd87d23c9ab68c75d2d92031cb68883b015602dc31896cb2d9e22dc115821d27fa089c1188801100a0cd48de88ad12a61bdc33395930da20814aac9099099e4574432891d12263b7476085cf0abe3874ac69084ad9711e44a856cd8b1a5abab68c22f043a089c11584e709c250144ac838712a6385c06390c32da23bccb03944eada337a46fa904ead93385c113821d045e5b24b6896cd1bd237d482756cdad9a3f0ab64c22f043a089c11580c91c2e0e1cb648ef328b25b142378467210a51243b496cb11555b4606580c908de22d40c59459031a44a47108e4721095b3e1fd83f921095b364a890d90eba4eaab65d34d21b15b266f48df5209d5b1e71a8e3103255b16098812523155016270940512b15b0e7898c7aad83254cb6089571b1a24b46c756c19b1a)) (q (ReplayFast.packedGroup 6 0x61164a986150ca246d2c21c83526415bee39996fab083164c4ab892b2726174474d92a12d1246a4309872b212960fe74b8ef0aa3f20d4a8f583d92aa091c0e5914aae534254b949096a637486c663922319b255b469689571a3a41ec98d5323a4524c8ac1dd05d23f160e63a9883710195c9e40c9726a0b341647ad5681ad023f0ac19d833114560de0c88977031d60d678a85d0a63b4c74b8655efabde5c32b88cc992e2160ce45a86372d2e22aac18c6f72fcd5dbe285976eb05f31bcbfb4f579fd63d5abefd7df070560b645c86e7285d60aea049386b0530a648e7578985425e22c13c3e301fa0de2c12d1cf07064ec442485caa05b1d4c9ea57c995ea2bccbe49340a25f41147ac9011225e3dcc8168f84afa70facbe958239d02530ac10c80f105a202ac0fc6f3232d6076132823eb037088c87758198c9e56aac0bc1b122cd563e2c6958eb02b4a9c9748ef4a46748cc31f5813a23a2ecac08c8b51151603e7829608b01b064c096885eb0172554a688fc5016643c2b8ac7292e295ade565894f16a22b84a0096b6b013255c44587292351507e7488e8b1d1e507ac03cdff22fd60163ae88a2b0071bdc363577b835e5deac00d32d1a6d5dbe1ef82bd2edd5efe0a9803b049a5efca6857798ca25de2797cc8f192258bc79757ff8ab65152ba4d74923355ff626c8fd0aff725445b2936323e5489e9138f7520ee2b2abfccb512f8b25445b293632f8951864aa908521e93c4eb888f1328c15fde64197ccafeb1bdcbf9c0b721dd5fc6b06874b27a95ede1f197b6afdf0cb474991d2ae3f2564270971ea83b3824a0e5731865a3a4c1c14ed19da25cc2be8c95503960ffc1fe97d0afc75f8c3a9960d27a95d7601a8192afd3253c01d83c52fd25d72bf6cbeb1f055fae69f96331a815f8ebf1960d0eba228cb5c94452e32253c01d83c52eba498cbf4d2bf28115f9e32786d9232d415e95e909520ad5e1e27983c32f0d5f967b0952d0dee43babaec03b2eb95f8e237960d0eba22aabf0cf6111515f7eb2294f39bf253cabeecb812e195f6e23788a8a517502494557d9861e5132bebd34b2e4556b6ad68958afab132426257d3869a5eda91fd23f21d141062679040afa3559482857cf8af65ef2be6cc972e215f2e01d94bea3130c648c457c99e065822be3cf4325415246bae949105e55f167bf905ca277021489d57c3839e074477757c181624cbabdfc19d03195ef632993ccaf770a5c8e757b9861e45d2bdbc08f06f15ed63329732af071d2cbc157b38cce43ba8c3c613111a181c3509186af6307fc4cd8200af5f5594bd6c1292f415eae82e8ba6a3df2b84a0091eea3e341748f8572d8b0e5cb2bd4cf59248b44bc81656a9ad524912bd3cc7119055e9666197a3992e5c4465957a1848e054ca7f579f88da258abced72b1e0a434291fcbb112a62b2c4a78ae12f1e5004a1a923f223a2e72a05cba728155e6e7c08ba717ce502e5d894ef1776502abcccd3319663484bcbccc32a7d5e5647f88f4af272f9c7c05791a0ba2e9c5dd544787065914a23578f9596253c570940124755e3687193e6af17136426490a0af1359147c3578784ae58b2bc2c2fb12fa0be28d0c8b312ae508c8158915234147de8fb90e8a63748a4a5b9323a6464c6aba0c24703965d02bc1c8cb27a959d64aa82472ce95e0669f96df1a815dfe1e8976caeeb5dd441d9768aefb57dcbbdc25303195de630a9560aeef13648135775ae42253c227911928895dce02480a924bd5dc677890ad8aba3c8a9aac10926a942ae85590aca75f24149d75239806248e2bb7c345078a02dc1db5179806245e2bb6c8350eba202abb5c25b07ae58b2bb4c8150ea62032bb3cef12ecb163cac75763a4824912bb0c0b72a4d5d7e1a283c524d55c563d39714aebb0f14179557392b22414ab9575bab6256fab7dcee72df5477e7ff91deaeb3210c2c985d0aeaf072caca8952a6eb1c949ba5755868a0f1496552a98cce4aa2ba5d7352e95559eab3823eaea745e4777575192aa0304995574f84c209048a5574da12a4732afac6652be95b264aa863123295c86b9096c8aa47091ca9150c193d64302ba5d0c125795d267508faeae875ad43339051048e2552b90d7210f725c62b90d721089a2564ba19684ae3b5c744ab5747a1e246f2ba2c81923355d0e4ac83452e85496e773925aabeb1644afa573b9ec23982ba1d74312b2072c4a9844d08925cec220844f08a225449c7895725225c643dd8f610dee43baba1c959089a1124267914eae830994882573f90920f8c95e525b8e2a496aae8c71524b5498687593e6ae77113422496b526015c86b90973b066a0d14930573bae76255c23c8950ae7b03149a5573bae425cec47f973d2e425744b73573d8f7223d2ae8d73b11ca5c62730c8b50e9622b2b9dd73b12a139d6422915aaddf1ebcb77573b889a1124813841f12b21144b068953125a5cd4860973b2e4239d493f97211cea254c37b8e61018243ba730c44d089239d43ae972112a61bdcb069027083e24b4b9a8441089e1144456954121de5c6445a80b71cc200fc40c87fd2ba246b4b92573b92aa570c12381cb229643dc41d92bca1833a2c7479724a57b4e4c9ca51ad9d164e529adcc7b18e2433c641970b28c232dc9ad4e7591421134b9089531cea570c31c86371e3e46b273ad60d089a) (q (ReplayFast.packedGroup 6 0x5dae231976a9e331bdc78c590b8a1202acc85547f92ae1384a3f590d87be0edac85c16b04ca567ac84c65b0dae46529a3c79f268d5c163a588b52e09641e1189194b20b1b648ca562faff2502a909cc7b242e484c6478c912c5e321c3d3943321a2640e5e88f82b1db465c33e92a4b15f11bc4554f599eb262bcb0698ed089a448a945d28b1ddd64060fb81e11fa163fe7ba983115995ff626497fca04b46a44f590249eb33d64c57586392a624acc3158fd8c2217f499e58fb8d82228abdfc8b50e9622aac57d60d31da62bcbdf9122b1f3178407051238f6e1eecb16cf6130095df601d83c522f94a969528952ae43164c8d957bf88825efabbbc6f7257963d6a9a8ef2af7f5efcc5787bd12a21ee4c7a84492eee5c82c7ad8af2c1a63d4c76572188f611c44d39721089e253c978803b07960f5cbbe8962b1eb1edc3dd973ab1a31d244a9864f31a15efe4ac87b92b5a254ac08d11b2cf539e69a595f0b1d337fc11f577592b2199c490915cb1db2544c76977508f263a2bbad77531da255473c85090eba228a73cc9552eea072c123895126c62d449138f7d2fba254c5d8943724062eac5df9359240a48245ef97ed241a34b44ab98ed02a62d94c1e95af2e263dfc73c819d1a3a4174c57907b28161ef43dc87af2f2635ec65f95992f166044b9084412f7e253ac08cd4f302222a4633846f18de5efc8e390cf191263d490890e72e1658b48918cdf0ffe228ab16cc8f2a260bacb1658f799365c2abbac9590f725dd2c7acacb129e2b84bc79401214d39963a593d4a14f5a9c88e987eafc711bc42f5775aeea5f8ac79d87f247663cac76d8ed315e282c3dc895912aa142c3ae8ff2b1e3445c63358edb15e1eec3db89550f7225640e596190f5e1ef4bc5895102a660f40ce826104ca39e487b98ed12a65e8409598f10ffe1ff4b46978707660eac1d193d51156253cbc290a71cca4fc44b18327063e1e547798feb2c8a1384c37974ab1e74474b5358f18eba20ec78b58ef835a53fa795c0c104ca3caabdfd7bf12a963b64a8895502a65c8422088a1129e20ecc76819d2f9563b69bf8f16b1d70954a46514d92aa075405c914cb1d31d744515755858e5d52c73cf05262d63964aa850b048e5f42c71d34b2bb9638614c9174b1bf2554123934b2b5d63768688eff2e553e162c39036a02340447c258db8db21b42c6cd0f13135635e1dd93b4b1ab210cc205813a47a604c8fa58d39f064832c68c83b0dee4a9c958cfb52562156c7dd4f5b99aa3d6ac67c1cb313702acc4d58cd86624c0aaa9c0ad2aa5632eacc8c86b19300d48e358c799ae3d6ac62c25d2c9152ee20190831f2e52eac61cf152ce1630676a85cab17f40ac4b288bd10c562f641e95ecb177279481b58b982ba5c8a7d6c91f1f5a6252c5bc8ff290562d630195f8b16725540b09685132660f2c58c1cb202d62bebba97e2b15b43c4126823eb15751647795119858e4462c54c8ff2905507e77b90829ed3255c49090c10dee5cd495e4f7b9ef63da2860c9572182507ab66d6cd2a1160760e582472a9e607280bc331202d629e27092951f316296a779792b1472bd4b048af2b1434c044e59894b13f272c8a7589d857a554ac4dc24d02a66072c4ccf6b1efd625e64d970eb11b0d14c4658958672405ac17d82f1965624e01d83c522fd44168789104b123133c0428200a2c7198c2fe861122c5623e327963ab11b13848de5421af9a5c44b17924128425a9ac45c15330795d060a997409eb31134bf152459a4634cc6a490e3208a40447c292451eb23514c44cd1d24995bdeb7b8eeeac5720d4b15588784aa07dca46588599923362c41cfeb20e562064948e74a25f350c897587f973a2ec4a1a587d92524b9ac3dc837100d56ce26b84c923895a4eb49820927e1496e31b925b1ec143565e38bc921aa56cac3ccd4730ef34fca458d40b0eb248c47a5873a9ae3e3c7775219a65a4f3a7b7d0852a96253aaaace7b2aa94dc61e79370a8ff373c6e5947ea4ff5ad493f51df9d0639ec8ef568b83a6373cb4555d39cfe3a14ae952a98dbe4aa2c11ce7b30454b4e3a692d2ad1b25540e5968ca41b48347b74f3d9e7a3dba907d20d241d3dce79e920ea02340447b94f7ba0223deab85d70b243161c6b858cb8ae1f5c2c65b4f299e525c3a901d2032e1d3e0e5f68f82ae1b2e0cb86586f89ce255c4968952a2770f0489d568f857a5a3ac0cd81912a95f9ebf38954aebf142cbaf586dafce2552c01d80312a95e2ebc58958a08341044ac586bafce2552c34c7b92e3157463d895d0ae1311bcb8450b59cf642d2ae3d5c712b1565e7419596a06b40d44ab586784b21baac32d6b50ce560c6c188954af9f1eecbe7578788da5e1a91cc0a924715afeb5f894ead135a244ab5639814e58e2b2cc2892cb13f867f08956a82f505c4a852b58cc6185495a4f53825a3d4ac31c615292561860e8807903f9603e57a8af3301e4d02c2fc0b70dee465ac2eceaf2365524e4a98593292546461489190ade30b24b78585b92ae1854b8e585982a2498ac2bc6f72dd961564139524a1d305540a88eeea86b50d4874555daaba3d82b78c1552de1614e37086d520555e366a38d7b2f1961463ae88a2b09f193c368584d825a53fac25cbd124793e0609681fca3eb47d47c0548fa91e253ac24c8b50e36217ac23c837100d) (ReplayFast.packedGroup 6 0x24040429474b2f765ecafc570591965c12d24c9591242434a8e4c24b2391691e74995b8b2e765cc4ac566191f65982d04d7c33411691674d8ef49f030a3c1a98f8110bd49866a18d7924c1690e23295b4b48302148cc835eb07f3accc1f5a3f851e0d7a98fc5a70b9d4d866689361263d671684a8ef50b12174ab97c6df2e5e6712d1ec65b12024572d1dc03f05e95136146944d34733964adc59c9929e00ecce45a3782d61434ae7938eb46b0a2c1af55ab92aa3d8433395aab467011c7e05a3192a2099486b5a2f92aa3d8437b90eea6b735e49ad519d8abe64b2bd9d7b312a9467e27b919eb4570f0403d9a2b233a0d8c70b9412b45b03fc9285a2b878201ec1af4de7a4da3bcc6f38fc0a8c7134c1cd94629cf3092473c538985164e22b7dc8cb2df565e623394bca85f253ca179978b453133c19c835ead2b255436c96952329689e46595f29bd7440c6f58f3ab44b20ec78b5a23a28e27cc8775a21b25a687e4d09168b43b020cd0dc38b06c56866a4980f501ee3c6c79d5a178b9604142eb5a1588ce5f2ad09d66929e60d9ad08c60912023b32d07c959341b1f14a03532b92aa43c4aa7932ab4170cd43dc95b8b413517c4a95a078dee2344c5e59dfb3be152486e59dfb3be5abc3e79770b40b0f3c01b965eb40718244808864b4033e1cb4980832f6167fe4a993330c9e4a929a9c63126a567f63e3951eb3f70cbc1458364b3f3232c3ae95f2a3334264267915c9f4b47347d2919901120f441af59f790920f8c4025623ac4646e2aecc249099e072caec59f58396133ca2759f38fde1fd44b259f18e2651f2cf7c66d279967b64a7881f261167ae7f5873306f967a64ac865512423ee2cf3c2872bf567964a78037020245f2cf1d98b2f256786a069372b3bf5abc992517b929e0a2c14694b91de63e748bd547b8cb651eaceece251c5a5042cedd3651f8567661479438b3af2544779926d1c5251dacccc08333325ec2abfc7b92afd66be28489550a0e12c424d99af0a122554ceb86710cde55eacebc5091142600c4a959afb35e199c4a959af88ce20ec78b880512a2055ccd7929b27f6254acd7c955295666bc37b8952a9570f447e194a706ce020ca5559d5861e20ec40283d128996326c648ef2b3a70954aec59d192a249b4779813328ed67264a794593391673e2af878cb39b5114ce5c6370c723f6ace4cf9d24a9671e7788fdb23d9671694d8ef2b3871ee48a14e119c226662ce0c94f035a49b47ce99bf81024672cded27926e1652e8a0994ab377180c7ed59b99fb657aacdbc90111e966364ab81ad036249b414c998cb3672404cd959b59e162592cd9c7c528d166c64aa86d30de2465a7dfc6f91f7d66be96b92d1211166b61288202ad470a34b5159ab84b21b6488859a992b2138493991c2b34f253c1e7945c9c0f020ca9a83689c27384c703837eb34b385c704837ead3755ecb4d507592aa093483a59a39dde3f3ccd0d4292ad552863a99451100a253c04094a0b29b25440a9994ca94f529c1b059999c32529cccc5925a40225445b28b6d3249667e5d2895317824d62a28c75328a13e4e4a7824d1f2566766ed8dd5011a3f0c1bf4faf929e160440c8faeb33720d43ae87330f19666670c8e1106c15b5684d96d4a58f4b1c7785997865e0a7c8e759959dce5dc2c7ece7d31f9664e1ef999185425912cc7c08b1ddd6636a239072b3173dd49008b6d2fba502acc4cd4727cf438c9f359879ec25482cc2c6592291660e4a891031ca249b2cc0c8b711493f364a986f71f9965fe9cb95e2b2fb06c401a980cb2f74a84be3855b0b9d65e69cb9198ac5f58bc7c15813a3e6604aa1acbb3286945ae18e916aa55b1cbc956597792b23f6c8a859758c9e49dac9dcdc91f1201f48c2537396ee2de44a893733275517e4ac866728bd65ce3339158b2e325643e2909eb2df0cb49345839903e1f14c1c596d92b2247cb1e596b9f86525acb4d0f91159659eb5a9402b2cb0dfc424878cb2c713ec2828962b2c325642849302a3eb253c04282552221549640b9524a0bb3dd49008b6d2fba3dfc82e940b173a2ec48fa595f88ce4f1acaed6b503964b5ac44d0eb31123512cadd2cf08ce11728c0c079230158ae3d7962aa20b0994882592da1ee64b2c27c6f7309d472626a91c8b2b3013418651e38dee199cca052e5a5ca478acabc94f04aa624ac5bc7b9316d655681f921ab2a71ab4786576b89e25daab49c30f062a5a4aca8c26b1e4d653e4928e74b29b57dc881594ba73e3bba98ac26126295a4ec949692b293192ca3b594792a654b4a4959458b26254aba6c94f0dbe5d32ca1c5cf1d525f1aca0c6df0da164fe023831d061964f60b5850d08b964ee0dd8ef29c97395c7255939916e217ac9bc10b02223bcac9ac43b086e258a725ce4b22e564ce78a911f1ddd5e96a9e97a519a964c671881fab25f3bcc7c38047061944f641b913caecf3e6cbb3592d9e363ceac95c6d722ad64a6109820f1de5649e0e792c2b24b4d8cbee4e2b92ae1384715592392ae1e243c19024a36346c48da89f712a554e6a9c8d3eb2433c54c8fc1d123cd6476302888d10c5646e2c98fa70e5624ac3f459198abe515275eceb71d7a46c2c8bc75d2a8164560889166b227255c27093c2a68b4d14c8757c7910e2224be3591189be4ff2c87c55f009e172a87dc46721f5))))) (q (q (q (ReplayFast.packedGroup 6 0x6bfe96499dea8e73f6ca395afd8abe505a969c63925a54bfe3e692feb5f704340409182b08f1f14c235af986965852d7bc951036268cad7ac9530cce524ad79c5772b153a563a48ff2a91f253c40c86d9291e613cbe78e9535e318dcb4d5aef8de61b42d76c75d34496bae1478866a43355b4a9e8f1d24315cde2a785551dea5cdcc065ae988ce0afcb595a2fb45e6742830c9550c624182d0dc081343552fe779926d006a52fad73cea90b9e3a8c77a583db35e1ee447188e511ce1f3c3e88335233202141b19439070a0e2414790f904aa3d8444e96b912aa60f44a896870396099c93c9ae7306d4d0e12a9089268652fad73d08108d238e4b438206b5cb1d4cb685ae3b37a06329a7d34f12ad6b86a0b90db01de03cc8e95adf851e4a844305adda53e255ad6dc7d10f9e4b22a10cc832f9a50846485ad9b1fe5fe2d6bc467035a471ad6ad22b33116b4e14682f8b5a33dac7ba8ae12ee62b2ad67d27929fd3b7e3c68edf0f256b361d083d11ea16b2e28492d6a0d741ac4025a4387a6690acddc55d33756b264218f18b58f255c23b83f7221d62ce4aa8509316540ee270903a9d57058c1659386a36f46dc7559112b58b20ec7545ac39d6e4cf2d60d11d12a55c0e2c587ed0fd1489e9018f292402489c5b150bfa54e4ba485f9702b1a3254cc6886f725d16afe059803133416af64a8910313023fdad5dc9550c9e6ad2c95c50b12aa18c437b992ab57318c4452592b8c9e64aad5bc593106e1bdc2e85ab592aa18c4c0153db83964f6aa97c6672a5d6ace3e787d11fb643e4ad059118a026442d58c7c52af140968128956b55f232c77388a6b55b3bc439694eaad43253c07f96a0a6c3054cbe5580992ae232cc045145a28a3bfc9b05aab85320e1c1be58eb82ae63aad54c83b0e925972d53da9b12b16a967fc949eb54761bc4919038b5430214cfa5a9f89c20cc49d45a9d86624542d4dc90134b56a669e28f88a13f6364d49c2d72a3564f6163993ca1e32564878989ea26f0fb489b4e2388ce3e84d315a8b88e211ec4b15a8d8f3e3eeacedd9db06c56a46233803b1ca56a1684c849b22b94e161a29614b47734b44368d2e9f6f182445b8eccaca359447db51d992aa53dc87a5a878f8a20d43af9a871019651687b99450b9551e63af85492db23c8ad43da870ebe51e4a8091d907a21ccc41a88cb115a11a42ae9a3aaa03232c45154799cfa39eca3c83d1350e1d7c39988350f8a3bdc74b863912aa54049c288350e666a1c73e8e7b28f218e44aa8e972a020f443af891f0f8a14340b988cb0f1a1e5c4a8831721f6119c17a82fb350a390cd489a8d3516060410c95651c466a4a9c2d9f92caa232c23789510f1a1e5cb5c8317214a0bd417d803b129e206414593852d6a43c484f5385b5224e1419c82472112133ca555385923e1f14cb8915510aa22144a9868b27096a2ed458fe4aa030af4a805a97865a6872d1dc78d0f2e3c8c18b9a3ab52b39fc73d93e191964f82d49d10306163fdad48c0c12d7239fc73d8f61048e3f52d42d6b535096a3e20e8f3ab51b5094d45d0f72b9a254aabcc91f2af227d48ac5421af9a50843d38c8eb5132554124934b1fa5659e78d94b0b50f6a1cb0f5a83aa7a410c66a5a878f8a20d4d43875f10196a1e3af8733106a6a1c4a89a8312aa143440f894f016e247c3e2816b32ce5a348ac5a87acaa232c3b688a31d2e1e5ad42c4b722b16a0e73f8e7b2e096a061c694acb45f68c4d17579592465e52ae8c75b2ba1627e4ac989f21415e563d99794b4ff08ac10e8200b4fb426447a5a7b9e36444ad3cc0cd01a20d7ad3bc61512a55676123959c9fbf0e044a98f150dee3f7ad3ac95907ee141cb8f5a738abe4f42cdfc94f1f3a66fc7794e819d0a3a04096933cb4e315dcb5f5a6f9fb62562d36c3e11e4d69ae9c88eeeaae72564a0c9572b4d325647fc909eb4cf1bdc4a95a658aea160c8a45a6382ae4e3a746ce8f1d1a628ad30d35712a544562a886df0b8946168c289530c2a1bdc88a5a5f84b21b64828598b87c65902794cf2916ee480ca1b8b5113522de2945c95102b218f2b97c6d92e5d3e061aa8f80b45768ac4a750aba1563ed442392b6aa2b5434a8a4e79816e39e2cbac6f732e94b1e83592c6b027604c82e4f459e8a4a2ac0ec15330395c9e3d79726abbf199caef59959ec266527b2cf65331566866e699a0b3c73d94cf15987b30e2552c54c7b93151629ec538958b0eb1f14c3a55559cfe5552b7dce7b2df564ee0e8993ab21364244aa57fdaffa2562bbed77d129d6416c828954a1f70afc87d58af88ce62bac62c3d33189624ec49894eb17b1becc5e5895b12a2562c50d8a112b162c6c588958a02f405c4ac588db11a2562c47c6f7311d56cead989589edf55947b757db88ce5f6ad2ed60d091140e64ac90392379696e4ac915d141e4542d11da2312a967be3e899eeb177254cc5d91b6aa4354844aa532985a24ca29cfc2d3273d60b647e982cb1031bf4c4055f58f6a57d2bb2c7b52ec95a2e6e5968aa9cb1f3ca725361a6c2333ad2cc083294d55e6abc8958b4af37646ea9372b4ab377c6ed9372a4c700ec93155158c723d8431b8f1f2a29694e37b8952b4a30a341c395b8a5734ae4cf69306a03720f4464901aa5bf230c96f5a4fa8ba49b2a15cf152855693601e917e9cc3232c7305a4ba132) (ReplayFast.packedGroup 6 0x54c43e2822b12b2392427090389c93255c724822b046254c4d518227045e60e441b9a190e6646a2d0cd4931e365834d929a191e316156b30949e9c93255c11582312a626a8cc1c8e4911166154b1e80c10156253c4ab822b046254c4d5198390f8a6cacd3e8837100e204cd3f86f10df240aad3fc0c10f8a201c4009839336608ac1189531354669fc46491dcb4ff02ac4a78813045608c4a989aa330724bdcc2986d12a1a1644a6c91b301121aa4d3f563db07208ac1189531354658f41989302b0ab1bdc2c991b31d5f164c37b8eae9d3f3a7c3ca58579c9202dc0609857129d611e36c95dea15f3a3c7459306b48b53e47b098da9d5f6adc41b8eaf348960e6a9882310456199c4ac84cf237d3ad64a986f70b263ad280cc6132e53255c44691a6b66325440279a5a9c9308ac118953112a6164c37b9aa31d6a199c4ac83312605696e4a881353637120c79d5b2f8226460ab6bd6d7365d4de637b9378aad31354ab4519185124642d06c55f1e3652c2990c843264154c6a988959341a254aa98c4cf2a626c6cd2d8e4936620874b94927307ee3bdc05e90193072510423790b8ae53133ca989b1b34b60874b9487c70f863d84c1c90af0886510484150afb60a255ab94db312a3d54c67249b312a95696ed2d8e490ece1d94a988952b6376c6c115821d1bfa60e40fe5a5b8c6222dc45283f7322e255aa98c6f72a615aee6ef8ddb025649b4bd05b31b63608bc115821d3662133cb7080c3018a49cc4ab8231363608ac7d684cf043a08bc4a89b312e9a377c6eb90830c625aec72486df043a08bc4a89b312e9a030c062927312ae03048419a5b044e5ca4857984725421bec379985525655aeec1c82032d76254c37b8593256a46cc3329aaeb0ab208cc2a50af8c625d344ab90af0c02254cafa9aaeae9b11bc45b9088ae533c0c74585db2e521bdc4a95729ae52157c74c90c72e9a4734b0690890d8211bc4545855b0a6615481554f183625e82d98db1b045608742678339366253c471095651c860ef47035b31818603149398957046208ac7d6822f044e6cc4782955f1bda3bcad98c0c3018a49cc4ab88cb366137b678d8decb6636cc406180c524e6255c19c84cf21065ab444696890c26254ab56c0c10186696c724822f043a4254b569a5b363608ac10e90f12d7e02240fe812d30721f74c2456ad851a5ab43b48e47115663ec71097091f495ab614683bd212a5bb436186bf21723e9423796aca1e31b048985b31818603149398957046208ac7d68ef336623c6c7a65b31844e08ac117823112a2030c06292732106255c7d68eff366243c4b0f984781860314939895701823924c2392a0a1e31b0caec88a8b08f20dc982561f92ae6cc439991a8b66358346f54ded92ae1cac44591a92c1a37aad09c3bd2b725e1472c8e0734263bcc6f6904eb0733884c1c9b31018202f405c954f1dfa587c939908312ae67f4702561f92b21f14a8f5b31b6622564d0689529c0b3d84d824e11aa6a020c70891c0b07320dc724983928a21d4c4ac80c501865594b2e90831dfa1f1c7b09b22b6633924118822b3662031406192732106255c7d6980911966c143998f4d0d8646a475b96ecb6636cc41e896e4b6636c6c267812d1c922544118822f04560874d988dc91ba23be47028dfd250667d410094a7051e0a347088ef31dfe5764431961f0c6e3814118822b308e3924118822b06e2381441b90a112a6694c2c990032a5d611ec2383712141587e41b94fb2af6587c878996cb6633884118822b1c8e6cc477b8de10662133c41b9287051e1d74cfe95bf355a627cc2d8952a50f0bcc221846f33fa42e431b94fab663388426782311f123bbc84192731dfa390cd1a89572b720224d98958b0ce20dc49435b319ec26c12878d0f112ae39d497b92a10de64c12aecc46f116e4a6ad69c30f35a5406641b86c30d8a18dca7d94db0b1e562c80c987aa257508c8955a5b9c926c6c115821d016602dc05780d3019e696caa584cf2bb238847778f9734693926d8d822b043a253c05980b7015e696c7248e212bb139264a780b3015e087411580b734b63bbc7248e4336621ebc04284cf28d96cc6bb0894eb65f11bc01d82f2b65b02142679a34b4b720dc4ac87c530f649641e896e734b6426404296351c423bbc7249a34b65722cc370882111f64582d94ce2104056c9e2ef88310ba16c6ed8d864f12a56c962af960d1e756b7643389e910c565b64028a0d10056c6ed8d894f016e02cc057996d361e49ccd6e9b0512ad6c8e3a988b511496b7631b863929b65112cb6d08312b265b43e29adcb64320dcd7994fab63f536ca8f5b1d8c6e5de2d8ddb1b106e6bcc4a9988f0c6e6c3631c94fab6370304d8d80c3018a49ccd875b1bb636255cd86988f12a56c6ed5b8952b61b65b4d7983af07466c34117821d0c6e18e4318950d1ec25c9ca6d95171dfa51f4cf890952aca0a3c7818e212f0a133cd0994feb6333cecd8bc55f0b9d6c56b259a12b6270a34bc24e75924a1bec4648e74b62317642ed9397120e4c1ad87da9b12b16c363b483b3106e20043e387c31ec2623c4a95b0babee53fad84d36320b96c1e7739500b60b232cc285607b0de581a6f2c75d2a01650631899409c8f391c6f28eeeb6031d74d805b039f86529aa08c9511f8637ac022847b25465042d80d9cd2a01)) (q (ReplayFast.packedGroup 6 0x8ac113821d015603d407880f9129e3fdc36a81b5035a06c48d790490d3e1aa4d94954eb287650c2e89b2529fa1634abb91a32542185474e957b31f646ba9a2c227045654c4b6089591bce4d8474086f31dd6684c4a99857045e08749a280ab01ea03c407c894f06621b54727837906fe25447fb8e452a9e38840da926d235e384c70c869f04094d1611396c112b2379c9b08e810de63bacd0989531dda22347749857045e650c2e885870b1a4a849ad93450aae3a74d9295772dfa46bc3b298faa6c35b044ac8ee91196615c117822723522214b6783ff07fa253caa7934512a6184c84a4e81b0ae5b047748de7119622344ac822f043a25449ad8ffb1d0202acb6791a312a618549b086f70cca16342e88e9b30ba4a829b0d57b115662bca40936130ae5b044ac8de726b63b3c01d80af016638840bf8eef1c8e390c1e782f29d033a04465894f12a662f497b96e4a09339147e18380a6b708bc11384490806100479d90852a9e157c4a7909528aa254a6f3cee930ae3c6c20e88cb23453a0646580b7129e3ba4c2b80c32d82256406292732352223444590950182694c74085c92e96254a740c0b7129e223444590950182578c4a94fdfa5424092774d86f2d8208c4c585acf91961d744554ecf8ea64f527fdc8b71ff5684e77685e32f8d5b064a896c134254ef6b7094aaad835b0444580b7129e2234060977712a54d16209841d1e76157cd2950979f863bcc70994a6a4b323fc3dc9258ad835b0484b88cb1109425e4908952af733f0c14697b8a4b3496447a56c192a2684cc2b96c111963c6ca98822f044e031406180c1212e3c6c9a28952a12f254c81286150dee104c93990971e76517c9de8ee6a12f1e342af8f3b082640944a953bd8abe4ef29a2c3df12a20cb481286f708364d14d8d5a53b4a6173ab60d85730de105c46591a8a0bb2e7463391f720ba31c4b6057298ed20afc4515857b0ae2542a02d4052c85537e27094dea07740ec4ac53a7825a218a851c95909c240e2c2bd8572146615c1e89531274e5ca484b8231045e43ec76783350ff21f443e79a5125de3d84b5d88a5114622cc45795d929563f0c7798989359e61bc77489532932244c78a8e09011a65fca715acfa332199c4a94ecfb0ae1d7440050a38eba201284bc7b9100e20644a796cf12ae62dc4a9572984626336c668958b5df1b4cd775019a032255a76fd90f3635397672e992eb0af615c05b894f046208ac3ae8819101a1ee49805857b0ae4e9c11882bd018202dca98822f045608741968ed32aca4c04196894f07be3b7c150829712a6255c77d86f712424e4c094918b29fe3c6c9369729234e222c95090970aae3f6ca2f95eb21453b7e76f8ecf1e36386cd678fde9dbf255c09a8ecf8252462a769c29b251d615e118822b260202dc4a792a912a54e9e1158231274e030405b894f30ae08bc1138ed31d9e583446588c5119e6c944ab97232aca4d3c4a99405345e590a767d3a704563b3c4ab8ed3045e5c8cb5b5a2facc25152b5bc0c3018a6864ab24ecf9d9e254ad33c32d077a6942767ced3045608c49d380c1016e253cc2b822f1ed23b3c3b494492e465592767d3a7018202dc4a786f7272608ac118953130ae3b3c30992b1257a3c143338921270a3da476980c3018a08bc113878d315e5c542af904f1e7649b4210841f2c8a0e941ce82f502fa462cab28dd334314ac63a592b0b0af62344ab89531196615a769d3a7046208ac78d8ed31e364e9c06080b7129e699c4658ecf12a5699e9d380c3018a255c09a9a192ac93b4e4ac988d068a255c4a991bd1196579a767c9210dee60e44425a1985163d129d3d531197e3474118822f0456089c10e8cdf274e1d749008f17100220149018caf066a0f4490290433432319c767906f0f9e3d84d0989571a5e5b3c9a6894f15966cac76982310eba20047679a1312ae196cb67894f20de1f3c7b09a6731b53b4e5ce9a51175248247698b512bde5aec9b1999f174a483cb5b822b25861d747b0934d045e254caa7866725320e2cd1756b795c25adc76f940b280247e478d8b651f06604c4a98bb12866199caef86f7242616a42d99393207e173cbb8921b0aba156c740922327ea379c914940d214647dc9ad4edf90261d7479d8deb0abe254ca558edf2b22199c80091989da71d744028801066a3c5c4ab96cf129e41bc3e78f61269a08bc11386df1da65b3c4a78f1b2092677a769cfe128f2440c6f58e352bca401c4a994ab208e1b443469198b4271d7483788010f9e3d8478b8805045e645c46597db2fc30cd4b5d929b29564264267977512a53b3e19a9302b4331d7440083350462514c4a796cf12ae3984ce69302ad9b1bdcb6658578dee60e48125aa38f765ccac1cc88b111a4af2d46c55b351954c6a988952adaf00ec23796d6a90b00e40d8818c9c5f38bc7198190aaf355e44ac5617ac2e5214433846f24e158f62378467115139263e287c926056c6ed8d8950aa6354c4118822b1c9258f4c46963d045608c4a989839354639240609857016e253c113822f10866864d64855f209e254437b859334f63cec23c8ecf067a1574a4980c3043a5e5473287cd0f963fe4c1f97e11df65024b1d974d2aca46641459a129d9f1bdcbac85dd0b266c9c42187270fd262343f88ecf1da63c44c2a9423225a46aab1ed51f0462) (q (ReplayFast.packedGroup 6 0x390c92c80b7018255944a797771ed23bec37b8fdd2b9e1634d835259aa8e4d6c9a2872f13fe254c4908951045e49646f19667322e1d7422197e11001379eaa3935b268a1cbc4ff872912a6199c4a882310456030c05b80c1129e5ddc7b486f71fba458c2c692c31c466c1a824d2591bc6599c3ae880108ce645cbf05af98de21b42ce1c3312c2938863949776b5ff6bfc9a28e210c6e6c12710d34512a66bfc95a8efb1c42253caa38667124225449ad821d0e5227fc31b91632fb65ddc7fd95bd0182553cce19af92092599ad7fce21129e551c4a98667268a25449ad9aff01821bdc39489ff0e5e4af47b48fdd0b1a6c1c1638467346d478e96491e2b5ff38844a7954712a64d144a8935b045e08ac10e9aff120223dc84c98b70cce24846f3909911c620044038ec507a250e404487672d99379e6f391592c2a3b1c3e896e11ec2406caef957b0daa201440994ab28463fec45256cda3be3bc2d7fce21129e254caa393451242199c47a87d1066a4d6c763915d12a23faca988231045e08ac113821d13fe6c04d7f8ffb2d9a03d407880f907023f0c93c99dd29fd5b367b483f729bd3886710895301561bdc9a29547016e62dcb67866712424d6c39489ff0e5e5cd4b669b0120de200440295e521660cd41e8855d1dea3baca2a915d1d4260f4bb84e219df642144a993452a8e0cbcc5b866712420f3cd205a6d8662133ca534ffb836200e484e4de3ac5a1d748375b079ec26c1a9b0c0af210a3e8414592f0aa8f4d6c9a29547129e02dc05780b3045e645c3ae895112b26bb4b33833126c2420ccb0536193fe62544555547aa8e4d846f18959017a02e48419960a51f3e849474de39bc64d149ad8231045627fc4a986f72e9661bc80b536186622562aa3c9590662551c9b0960d1bc625644a8935b1fd654c41178227043a3fecd3680f501e2039407c838106f249e426f94ff1fee38847128f391f863d7c01c907922ce122c18a9a5cb4db4d146f18959046208ac2679a6cb12b133cb5d95d929554d86aa3934512b24d6c7f59531045e08ac113821d26c2625481788cb1ff61cbc3ae9851359e58b4402880125ea1b0c45990d710263a94b38986f092a4b9ccff93bcace359c49a691cea05f378c4ac9345046208ac2679a6caa8f08c4c66534da18e3f0ad36d0a130de254c37b9856b12b378c9a2823104560304c4a80c112b225449ad8feb2a6208c41178227092a132cd3683ab07060de49518f151f82157c2e586f712a56256850986f12a61bdcc2b536192a64d149b080c10dee4d146f1823104566254c37985791965d2a9b0d3610c6e6c126f1c959268a25449ad8feb2a6208c4117822b044e13848519a8f07fe104c20e855f1bc6440c7cb89530dee49e4c125345846208ac4ab934530ae089c117953126b64d144a9895112ae11e4b67894f1a5e3474118934d19be551c817958d27265b3c4a7935b29da5b3c4a7822f044e553c77d81350c621d74a3c95e4a7271d7440288011d8e0cd49c99ae12a9d4e4e6338b651e5248145658f75324a2eac90497f9174e534c907846712a211e486c936316a232bc4a78cbf15c21bdca0593931f0646b4a1993f517625e3c86796b72479433e63790cf19125c3c9088cc7207e488491192292536319c6378c8928025e74a5584cf1af26c9482e585792b20fdc85156b7a5365e72a76d1e30c5618bcaf296cd8efa5b329a6c951268a255cae78231269a25449a289572b9e08bc11594ed026a5c8a9a6c46734c54d169a28951269a255c11592c32d6d4d36115823112ae4d1485189532d9e08bc113894f0eba4d329a2c23104564d144a989572d9e253c117822730ae1d74a9889572d9e253c06080c3018a49cc9ad822f044e1bdc3338f1125ea3b7c97a86f71e221ddc3bc88ab1166564276fcedf2d821e14a2a95912cc21b848a88ec72bbd3b7e37b8edf25ea3c44196866712a21e3c2af904f24f20eacca1585792ae1d749a656c18b1a1e142e5535b92a64d6c33389512a625b044ab96cf129e615c11782270dee53f406280c30182573c939832d07566cac3ae8f1125ea56442af904f24f2650eca18411081e0e0aca1d9432c861054b309b18b2873cec20c8382ab231bdc33395910b9e177cb30900122b93b7e4a8848335ee43647e1957d2b02105478a8edea9fb4d6cb6089572d9e253c117822729fa4d6ca9896c112ae5b3c4a799432a8e1bdc4a89857045e089c4e483fb07f2110c86c954f0eba41bc4028801066a1f3caef90030b523c542e7929b2956157c7e190991e76501420c837ca9fb1d749a65b258db2577cd94c57733dd4d36aa3866712a241bc402880110260cd43e78f612bbe4d3445286d521b24494aec9049a33252aaca1d35b2d82255cb67894f0dee199cca0535bad8208c41159344aa874bbcaa19940a68b255c4ac84e1202d46b674491acaf6b1eecbda5b0996ca25445a89b08b427199c8ae4eed9242430a775d099010a0d7ad47c413351d46a681489651d0323dc47a4de7a8be4ad48f1862f1fb53ba67c3830cab6b0f34ada567181de03ccb3855478f72551ab60d8572d8225647748de71d02222c4e588cb23513a06118822b202d4d8678b88190ece3c7c4034de79dd25b044ac9857045e089c6f39361111a3a047758eed0de6684c4a99345092a12944e5935b328625443799531045e) (ReplayFast.packedGroup 6 0x6b64d5d54738ea651caa77db7916ca3ca498e9b6715c23dacbfc9abb174e4834a778f82b6fb2d94794931d17566d9c5ef8f3d36d65fb2dbccb651e526de43188bdf36fa489c6339b790c6a18b484d863136f625544a880ab04ca59344a99a891dfa43e42bb99eeb6fb2b847b5992536ce2eac79e9b6b2fd96dee3a9881f1fb6200adbcd22718ce1d4c91396d118cd56469049590b6ef5fb479e5591ab223cf2db9c8bb36e56dd69ac97ecb6e71d4c45257c596a250dc9018951263a626cd5d8ae11ed65f1285ac76121695936018816905925932db8c8c511596dbe7b59200abdf3dd4c478accb5772eac5d394d2a16b157485a5b6d87ee698a913d22717ba3dccdb6920536ce254c9048ba9173a255437b986b159a3dd4d5d95eeb6db2d947945227a44e254adb5c953176244747ee5b6581fe02040705227a44e50dc901895116ca4d8c5b697dd36ce483c5d89358ad3718e4b4d5ab9a4066d9e9028bab24114d665d58bbf26b1489e9138b5136ce48049019205324a2eac904920f333e254cb698b9ca44f6d9c9009203240a2f7c7b99209324a2eaa769c32f1da53bb64ac95751dda255adb3db67244e3dacdb38b510c623dd456686df15c22544c8589530dee1b4433186652af622dcd5c5227a44e6d92db4cf9d01c16d9e7ba8acd16a225645b28f2936ca4aa44a95b6597be6d7c7b95b6392aa6d8637b986ab6bf2ec44a992052416482488e8b9d1751392eac48e4b05e16d7612c824d23296d4e1649b52b6b7418c419979a9fdf25541238feeb6b3232c9ea5b57849a624abeac4d92fa950d68f99434b6ab04b442f5b5387820b0c01d8f8cb6a3207ccb6593b9b9e64ead10c95121ee3c6cd105b4f810a133ca3a5b4d90b24e32da5c0853496587c7775475839e51d2a1ad0a728696d261e7890106be0a3ca7a5b47916a569a756c08528e93c9e13584df09fe3c9a753cea71d5a46cada2c0491e756d0e1969a50b6831b8c8d755c7903a2012c54d8a92ade571ad9fc127025e100c8c5596b866265aad9eccbf1e6562ae146846731556cee40f85510ee95d1eba38958b5f3193c3699af89d3f3a7c3c65b3992a6193c37b92a6b66f424417a5b35a6c62542789cf132f994ab63a487cf25596cce4a895f702ae51daaadc959068a556a920c4cf24815db63d7976ca48361f4cd783f709895c46be697112d864902aa9c3c52aa551b623f8f26a50f47448c14de1b3425f0ab0fc3cf346961263958fde9d33253c9cc8e990ba543c6123909cb353256426799a8ad133bbc01999a2ad5b2554318953aae6719b4b99569192565a428d5c887235537b613597eeaabf2404c4f4e07a4da4736045837cb55f0e5c1ca95f6a33f135412b83bf233d4ace4aa952d30054776163850708b969feb5b990ca81f253c04283cf0492503ad3ec3f70a126152809c04f202544b60ab8ddf1bb6375c23c99d0ae47100cb91553baa762552c89d56f322561560e594deb3bf1434aea4e47924642367ff9158a7334e64846585d918622c4456512b8daa44acbcd56fd8d56254aa6fc33129bd384eb068479114539161e883bd2dc9687ed0f8f3ab29f234437d994e9c9f1d74b2a507fa0fe0622cd0c3cf365945067779141005e6682c7dc101006a03829edd3db12a955de9a591e6ae43248cb904e7984ca39e2a02c1531fa9570e4aa850d2b85589607f9624b63300ec23383c5058e394aa7ec33507160e02ca1d4b901c15b061c091cf1e2a61bc88956a39bb25a8aac8d99f2fd93f7e7ef8956b0fb42844e68fd09c0b39fc73d8e04b07b4cccc1e987c9dbf20eca16505d903e4192d32c7d134c948867ff8952a47b42642679774ad6f20ec9ad5a599f8669647795345a34222b2bcdc6d50dc22592834c957205641a290acdd31b9a25641fe8f98a9d71cc4a755649849e13d42369648a5070d04941592787fe649ab4dd7cf10325a6a908d211242a5b0c643567789c259dad2eda5d15c23dacaf797f92f354e4e26384cb12c56976d2e8acd1eea57bcbfc979ab4bb4c74bcd97f91eea2b2c4a8895334ba4c74bcd97f91eea2b2c4a993932d6a072c0e8940928f16976a8d97c334ba5ad40e58efd300651e47b08637268a02141e0828b3451433e12a972b006a49ba8d6c28925cd6b8641d872f2d5e1e327bfcf751efd51e6bf085b92dc953b6b5a89af232d4e4e6e58dd32f854d3641a9452a77b618ca6d52e79bbe3764cb5567183b607840c5502f9fd64092d2ec1cb12a949be5e3940d03ae49baa81c7af2a0541e60f081db24e13d7e5b697dc9e735fb40e58bdcaf37072c5ee979a9c4b3a4ca4b577192b20ce4aad565b810a0804c48965ab07b1be49994ea192ae3bcc7e1829906ce395c83955e59bd64df488157b99bbe3764bdc5825b04a254aba2d745129d67764a790950b79406e8198acc9d8f0f3ca2d56cd8e92416a762ce931f86094c08796469e430a7c79057e192aa1bdc8cb547f92ae120ca3f560f9032583a6f1c82132d93f765df8bd4a3872564270833123853da6cb688070f8e55eacd4c959066266a2b6bc8b52dad496663d91172fed6bfe41d935a9bcf23148004e199c1638641bf5049b4626742aa3c40f082a3cea8b1d1631de94d1673d8f1f2e65516e47f945aa6b74d6c1178951268a551c4a9892113fe1cbc8248de726b64d1439789ff0e526bfcaa389530cce)))) (q (q (ReplayFast.packedGroup 6 0x3f9687b86f71fc96ea677e872f12a26ea47428e7f1fb64a4497989532d1a248419c83bd058e1d64a8b8e83338e66bc94195b934520214044894f2e6a3efca41885b11ee23ec8c98e7f1d063a14ce389531fb61cbc4a89ba90eb2545c948892125e60ce41de95b934520224042894f2e6a520c42d88cb34fa40d28c9d50b2326231c81a83f708f2656a8c9d739102646a2b9ac9552b8620ecd3e838d11963a7cb9a974b2e4a42548f489e123255a3649099af2d6a199c4aa975102d65a3441d894f34fa232caeb974ab75707b4d365ba99d0a39fc7ed875910762002cb7c3bd32dd6e9e3de87b923796e966598cb52ec632bc40a8c66a2db255c8b989cb22d96e8e09a9679866659e2dd0c3d1077a2022dcfc8370dee57fac98ce3732616e762419abaabdb2324af65b57b6ae253aaafd0992abd4a7694e8958abf73bbc7c895faa36b05c44a85a21a36668848da5b9b82ae119c94d5b999a7e22546a051dd88ce4772cc8c4e133216e5ec7b9b952e15607e36a981eae1f625cb879b95ad86320adc9dabf1ddd6e460b08247047d6e3e78e9228a303253c1249180a36346ccc9691b0b71b253c1e0907cadd721bcb75573d92aa5094b9e90229bdf49b47798def238d5c3684d9176b0375ad487b981a9eeb3dd4b868b651efd6e2e4aa80c104ca3f92dc4c1f103f245fac8ad26d322a3bcad0fda1f12a16e1e2f385d0b70b215cd565b83a2fe03842f096feb703426448090a0b6ff518c4b1508d92424232b26d83b300e5e4a8a2d53d228a3352d5dc951009e0994863599d86c64d94a0957f1b6de48045708acb04aa50128a8cae128023de2a77d3632fb940a6417881110194406880902922b951ce9b191f0ab4f6854716948cb05349b4c14926d071e0e44afb57d389c20a84be9553baa762552d55c4e13555490619884e12f864902b7cce7b2d5e5be27f4c837321d6b464ac84e120816a6eb5b823eb6fb172c74b9a22adeb3dfc8f8591d9e3e450aa9dd2c92a756cee42488352ced440e88189509d874a8c881d1031f8204cc0228fc2a57720d43e387e8a22b20d43e38800b00f2ec48f84e039c06601a7b5cf6b2e1a2d94c4c5591b66a5eaa903d2072b216dde8fc981324126dacdbb589586626252762cec5129d3c96db78f24ae1f3274b875871993a61c2b85cc9d2e15484664d9870ab33566490858d3ab323222a19d43324216dd6a198c889f072f4c7c1579397a65e4a794cf2917513d067948baaa40b3ca49025203a4062ea2c09d203175547e69019204a7e74fcc8fc4f7da7e62e9a7bacf751ef948067ba92009ed73dac7be5a199ba26862d22c64f348952fe0a994be9c8f391c4ac5ae19d0a6b82d56d6af35593d967b29812b1fb19acc7e4eeda1063bb27d9c7291f653c9e1f68f26b67f059cd9f54fd8f8a53f29a3c7b9275d677ecef8954a027404c4a85553857a554ab91c15d2e455016a028954b47b68f44ac4eeb91fe3baad16da2d129d44de1349136a95f242ca575a4384b6690aca2c26532896afe1609abeb5636ac44ac5b678cd6586aaaace7d2aa9598eb318958ae671f04b99512da25a25429acd0f71e2a03f42ea5399a732253ac3ed87d12b159261e69648af730a5cbdc57c58b1a19948a456fb9cfa5bead6cdad928165f149f4509f906e536c4065b5f9e3e416ad6cc9530c9e6b6436b86312329502e41d935aaf8b489c63397c5103e3a52c92d4db22795f164a897c516a250dc90199252816093401d909d02c2119c05b9b7912b214244a98bb136be427c0ce81cb047d427ec9e8401213e4c7457093591ed66d9abe2d7c528166de44ac992506726582be2d40b36f22564c928509058e0f1405b922718ce0fdc4ab8339076e2304be28ae11ed6207c36c895102d61d24d5493471e826dd4c698577210644549c885d925753d0646086091e82154436c8ec336766474b7a8fb4b6771d3cd9d56f58afa5bd2cf8c74f0f8667c2dbad2c9309e254abe2db7912b25d54c9253ef8e924fbac92d40b36f2489c6338951324a5f143a989590a162d94794895317626d7c9a9931d31364d64dba57c5a44e319c41d9450b6eb3ce490657f9810a6944843592595c23dac900920312a62ec4daf96d3324a5fe49ac9b74b6cf483479c920124066494db3850b2ff25f14dba540bb062254abaac5072ea9634e5b28f29324a254c77c8bab36ce6dacc69940b2ff21b5c964984eb6eb502cc6958ff97ba2d94794895317626d7cc7f8f3d324a6dd2dbcdb7916ca3ca44a8922718ce6df45ef895317626d7c79e97ed26b264947b58f7515c22b34ae19032b6fb6df4b698952abdf20448025b7db6fa57bc5b28f29263a2eacdb39a9b12a26de40ab9b7d0c7218dc44e9ad908ce506c096803b263a489c633940b2ff26164c4381f51eea6b447f495a7159a0a3ca3983cf29dd6a6edb598d2a9df3e441af562f9fb66aa2dbcd22718ce6de4b1794ef2c5e489c633863136e553bed6c9ae50c6e18e49f48fdb2ec141be3a9906eac5f2d947949b79159a3dd4c928bab36ce2f7c79e9b6b2fd96de6dbc865512a56de6dbc922735ca319aaf7cb651e524c745d59b6712a66dacaf7962f24196de6dbc8951244e319c0ac9b7d0c6e18e4a77947335b2254cba08901353668f48a8977530de0cd44ab83e327525fc4cce9048b5b32d94794931d36ce2f7479e97ed12a6) (q (ReplayFast.packedGroup 6 0x686c7505281929e0f3c01d89571d965ad42af875d2502156cc0d81592f7e0fdc4a986f724ea380cbb3948caf7f5efc4ab93112221606e4a783cf00765ad47099b5d3036687c78d813312a61bdccba98031f8208ac0d8945d1de63c1498b98bb206e3c541989aaab5f76bec4a7511182b218dc2ae8cdf288a6734a6d8d7b12a632fcbdf8caf1d964a04d2e894f35b24c74566920130264d8c5a88b651efe5eaca698f392b3240fc821921b12ae1d7401d96b50abe1bdc93a911115c234749119043197e353c2ad8caf1a5e255c9b1855f2fbe34749119043197e353c5b28b51195e34bc566822317622f74a6a88ab29d61dec63d8c913196625c6638cd92ada4864a5b9b3d26465fdc69f8d4126ce31c444b98a331e55f7e82781b12f024c8ca5b956d19b2331cdef8c67116a445ca75989718f6632aa6ac46f20f144464a7803b353e4444040926d209e03dca6a5bfd87ee388abb3ce1f1c455456111822b3382413abdfd7bf12a540960aa9238af7f255cd769bbf2f7e6efc1a284e1204a545431b9766aa4b1b6c4599524af7f22d43ae97bf34fe6eb43c39bfca357230c45791aa9d97156c7655515929e6bb41e2875d0076193cbe786f732ea5b4c93a90252a2a3fac3c288ab08de52040c694592fbe07d4c4957df87660eacbef82f4a04b193c4a786f724ea65d4d7698032fe642e4dab81f529015576a86955c9d97276c2ae8ecb0abe254c37b90250c9e253c37b927500766bb419c875d079e13847c79bbf311a1314dd392f5290e3c441ad905b122645fc7d586d330bd40964ab902536724a82765c55b12a6193c7658e9f129e00ecd9c86f72da665d493a88cb0eba4304c578ef5031a06d48c355538672554a765ce9f129e00ec1e789533672193c37b92a124ea0cc4aaf9617051e3dda8b1c3f721f53a7e2ad8e9ea6230ce44a783cf324e0214d96894f25f2655addfc47923b93a7e74f9bbf08de0cc44a7803b12a6193c37b997524ea5164a42818d1f86133c9b85bbf92ae1d741988e9f0aba253c4a99bbf12a6193c37b927532ea1d749d5955f23ba40eca46944511ca04b47ed93111d9a458addfc8a5377e157c4ab84e11f1e5382ddfd9cd377d3a7eb698952a3bb0fdc8ee5a7f9d2e5682a75c7810f1622aa974c801375a536ad10c953125616449999a20a61f24044a9895729061574d9c8fdb254241327dec95711963ef2c68cf152dfd653eca78953277a1bdc2c9892b27de634440e8811118e67faddfc4e1202d4abe74b86d0a7774eec9575767aba25d9a8eec15723b93e3e4a7803b0dee193c97683ff32ea49d47c78e07b05649cad03dbe9351f3c7cb8c50a392a66f0c32798db37e261ac27099cd316137b61318decae8f3f6c4015bffb7866fa4dff833137e213842af89530c9e5f9cc6d8e9702da5924cdc875d2e8e232c85183f708366a3c8109acf04ce4a8c4599a0713b64ec470350a391961384198928912a6193c85181d50446388cdde9bbf359e0e0c1be88b310923c54af68e07a1764a92ba3c4e106624a24b2496b729ae0a84b448dc92e8e102cd4790212f72099c9518e06a5134a24b455bffb7fe1b644a9864f3786465c495930f25d2193cdf498db29f2691474b950d0e6253acd3f88cb106a3a7c3ca8ecb1de96ffe4a99bc3348a1f0ca8f5bfd9e3e5da2dfdc953124242fa9c1c55f1e3645dadf8c957378615742ad9b39254240964a9864f12ae232cd8e902537e24e0adfcc8bd266556a6b888cb2a9df2db4a7752e992a624ac97459f3b3e656a2dfbc15302b2688adfac28f35b96fceaec8ef2b4ff142c1de8339057a69fadf8c95721824c5c2c692a4b7df142c8a357f78ef61e2cbfb5bed9fb62404a415beb9dde50fcc9d807d06de69b2cd9c65b33655fe69b18b5106625eacc4c8f7f25a2133cb5d8ae115960f3cd0d97f8b5e71964d795be98cae18dcc6d5a698c6e69a2df3d7cd30e14656a989194b7cb22d44525b518ea66d42df1c2c737756f86a8f99fd0f8658b2bfbcc912fed6b068629ac0b0eb2404c3a595189ba0f9cca85bb7b1966edadefcc6f379d6f7620f84231e755d9e2ae9766b7b764b48d15bd98f863d82debd7ab30756f560ac81532329496e31b95f51f36496abfbcc7b2fed6f4e0ac81572a016f46a048e52a75f1ee49d75bcfb1a65c3ade6c84907c62002935c2c7077a49aacc6d98d209d6f2e4659506ae8b00ec01f9744b7930cc419a96e2b78f256427083f723756f1605a9390b7871bdc4a95bc1a5366944b5d84cf34b16efe2108425343d6ef64a8815324f2413adddc7691196228abbfc9bb2efd6ee640f8fdb2d995aa623790b8b13b0ce41de989cb5836b04b545145a28a3482ddbd121312d6ed6b5a9acab7672e74b265bb189ba135c4b15baf9e664862a3ec2f3051e51f274fc72f1d3d3dde0428f76a3370d9ca4b8361129e02241e886d92335666e465999aaf6f5edcb789272a7270f041e896e49c9b377c6ec97bf115611bc01d828d079e5dec178831f0642396c726843309024e4ccb55bad8c6e2292d38c6d934e1575e0d8804722cd464e93a80e0ae6b6dac5ce999eb6eb31bcdba5a2992b25f0cc504ffd86f6270c1c0561b9de23d84b0d515b919224948ad5a5fa13224048e15b8b92aa142cdc5538f82d64e3a6ffc94f011237fcd2f8ffca23f023c88f59c798e2439ab46db431de5) (ReplayFast.packedGroup 6 0x49ec9b18159301e1d7431c8637298632bc4ac833120862d44a1b931d30266dac5b28d1d19be34bc4ab89530c9e44745d88c7b1af632fcd6c803b079e1bdcc1896e510764034a0597f918ce2eec9099903207e5a6490d9223275e49d469f8d4126ce5b1c44b843d257a3e740429192a75f48a49f38d471a6e52dcab68cd9198e625cab096bb275d66265658f7f2f562eecc81920d30625b948068e4518ce484c81f921b3312612cbc79a9f04ca5aec2679a1d295649b4b6ec045209d630663d98cb261d4ebe26794aab313488c63d9699195e34bc65f930f18de331c6418cd9243255b479994b72f9a34dcab08e89245e5e04cc4563b85ba4e42c07cd7b16a250dc98e981336d62ec44a9911d23f2482c5b28acd1efe5eac5dd9903241a253c68e8cdf0c9e6bb437b9275301e2f74a0593e8b01f2d44657894f00762b348218d2f18f632fcb3d959931964c3c81f8cc72436336491192192ada3ccca5b935b1a6e48bc9f38d4723ea34fc9b38ae12d8e603cc7955d79f0e575c7795965a846230c45559ebb3d6659276cc5e128aa254ac26d48b24da613443258218eba608293dd27b2da6254a93dc65b24f6254c76c86f72c766fa431c99b8a4f73b6493d8953275e6302b60c2a10906013c13296c0a75f196cc1889010dee58ecd929be90c723bf4cbb947f0a165a3ac60ced912a6196c37b99cd2c7537ee6fd9688b3ff67fcc6085d49db3196c76c895312424ebcb6e894f24f655ccbdb96b702a60934d8e99b90c721d9c79195a108de0f3c7a39ae306b25b5a975c3eb2cfe4122bdbc9531db2196cd8e99b90c72600ac39c95728fe61ca76cced92f6d5b06d0f9bbd1e365b02bdbd27b12ae0a844a995730cb65edc1ef832d25d6196c4ab89012c8649ecbdb832d274249e415083df06f2120c4a7804f015a03f48b4910302666f5412c9680af6f196cbdb8952b53b0cd4d4e52eb8dee600c31b86392a123f6c78a92eb06f149ee4a9927b363a3814df6527b8cb649ec4a986f72c7618e431b92e3120265daca0c90132ed61ae2398e92a5c749ec971865b12a61bdcb1d99cd30d65d0441d875d0cb61bdcb1d863925ea6502882c81328454abe4099738a5c761a493dced924f568b64a7824d345a4ea48244ed9929e255cb6793e8a4f7254ccba89530cb6600c31c86370cb6255c48096432f6e0cb437b894f2ae61d7441d906332ee3f6c93d92f51e22203436d88f5122640047608ed90b9e1e4c05696a125c5663657098f2af6f6734c015827868a0d24acd5495a92a6032971c3e312ae3fac97198272f6e03eccc6535b98e2320c78958a3b1e2490ac84c32d07c659aaab9d5730cb66f0c4a998693212628c36c919713b64d6cb1d8637255e24043ae92f5220a087ccc5994132ed44164a995730db2196cde1919713b64d6cc51963b02da157c9c391051dfa6c92c51d5730cb66f0c36c9197048e55ccc8482c905861da4882d5730cb66f0c48086d92c7618dc95799772ae661a432d9bc312a64bd4c8486d9232e276cb1d816d255e4414ca0c9011e22196cb1d86d9232e05b4ca098a320b66c94d9588f510264b34489900126664af49cb91af0c0e3aecc4a8864b213196cde199cd2c7555ceab986313212253caf5865b0dae3d9c4a7808536ad55ceab993852bd56b8e01d9ae2a70b254c49086f73672253c32d855b302a3c149c28259049a418a9c2c8cb275e24844a7803b0cb64e140aa815902a26eecbfa91312fb63e529c2c65b270a253c01d83c512026f949509a85343649b4a7f818d025a5b6aab9d5730c624c8aab9c94f2ae642e4237803b129e57ac32d9b5d24e2254cbfa81f531253e364a783c505163e32726d60d2756393423792d8aae755ccaf586390c6e3f6c4ab865b26224752ac7d7cd2ac25e02ab9c95337ca18e431b9573095e506432d890102b2255cb21894f2b1e3d8412a87150076585cb6f948508de65f2b6fc55b1dce5b7cc4195d2abd757ac6f29ba6b5df196cd7755ef905e57baaf5dba70c6e18e47ed95eb12a56e9e4a9865b129e51143e787d11ec2255cc0196cf27d1628edf48fdaa64722dc85c56739e6659cadb8c15302b243ba76dcbc92dfa2f1ada9cddf1bba59f2744ce871d123cba747ce8f1d223cbaab0cdd51bae59f2df2d39332ea254a987d89731e26f7a9c9c55b2726254c7658959261e157c2ae89590cb6253c37b927537ca11e41e08901347a61bc4ed96e30f9e1f447ed8f610c0655848f297f51e364e0c79d81b104ca593c929926d36320a64b7595f8b7cb256432d894f2dc61d743e787d11fb63d84df28efb375a5fd4da9846f00764e747ca53939d96254c2ae89db216e254c7659a0f347a61bc37b9aab12ae157c4ac865b129e5b8cce69393066a47949d49515313542de4ac865b347a247448986f72dc66734b72875d1fb61b44d7c90b72c9e3b6c760942336e1535603d8fa0b54f256432d9aa6afbf256432d9b0eb55725644909a3ca637347465f9043263558a6b149372a0f35f3c9488ef09bc3073c7c48de0a5030e34a5353cfa56a6fb2b52ccaf20865a92a57c81d295d54f678a981ab67b35ecd9e953d265a4f3a765cecb129e00ec940991711961d74c579078a2230a34cdf53819a7e3504a9c93f5112a4e02c62c46d31895d9e81394dd07fa68a2bdfc1b1209d606e1988fc329313e163518f849d43))) (q (ReplayFast.packedGroup 6 0x3d0c9c05ba3a7526e8c7284de79bce22b2a3dd47f28f6254cdaa865b0dee4794ca0847923b93ed67da9138b283196c37b91e5303218dcca051dda3ba6732b18d9af355551ee4a99b550cb6255c37b892123ca51ec3e887cf1ec16d564a99b550c9e1b5cbf05acb8c9e1bdcd655b5592b251fc0ab9b5507ee1384b1889532c5252341989900aa4b1dac3b69adcb6ab2564daa963128fe055c23383312a496d56b18895728fe055c4a9890d0c9e5f3cd8e98192c52600c778948d113a1c54daa5767b7fe4e4ab14c64f0dee49d2b18c94f3062254aa64cef125925322c91d923111e5ee2a3fc9532da651fa9b4d3692c6258a2905c82f1022201292bccbf24ad49ee3db9994b22b0c6cc8a547fa8fe49ec4ac920b12ae1384c58976719be49ec4ac98250662410c65789530dee193ca47927524ee3474a61920b12ae0a842418bb116a250dc9b18d7b1a9e32fc5ee9b61159a2d94c7f931d1efe604cbd59b6b314a5fb4acc903f24364484812803b15c23b14c9f954118e2319cde790e7198e5f3466c9baeaecf49ec4ac948f29865dbc93d89592416255c270833128fe254cdb09766b04b6094d764ec592ae04ccb63916cb04b49ec4ac94c3291e5dbc9058957298649ec4ac834509c24e844a986f70c9e523c93a92773006606431b92793049523ea3f895324f62564905895709c2253cc589830ad37253cc1896b72a1a5a6aa3fc9532986482c4ab927b12b251fca478ec52cca1404114927b12b20cc437b864f24ee1384a6182a109066bdc86c981b1f863c541c193ad321e0f6cc3c8fc0accb3b148218caf2cca337c4a9920b12ae49ec4ac94c328fe523c68e8d2f17622d44a1b93631af6353c65f8bdd36c22b345b298ff263a3dfcc0997ab36d66294bf69599207e486c91192191d8a410c65f8caf17ba2d44a1b89530c9e4c74c099b6b2fda63fc9b19b61159a2d947bf97ab314a566481f921b24f62564198966519be1bdc9058957298651fca47927524ee347427082a109062ec46bd8d4f116a61ccaa09623026612648b696c727b26fd4d3c521998ce44848128c6f37be2b846638cd9243255b479994b72f9a34dc873922f27ce63caaa0d22316ca2b341989043195e1bdc93a92771a5e4d8c5a88cbf204a0f3c570993f18e26f3c6638cd92ada52dc69b954135a964fe1e798f334a24d02c39c03b30e6013416093869d8b6bb4b32c9530dee193c905895724f62564a61927709c20a8424183df068a4e84279850b076a13fc1d8966533226d8478a83871d8a375c9e899d10abe5422762c2a109063b14c9f8fc2b04b5f3c4868ef10e2a00eca4a548f8dee193c93b927b12b21384a6182a10906253ca4798312d6e1404114833135ee4364c0d8fc3304a0e0c2af83db1f82592ca6b8dfb3605523e4a7948f0a1660c2905d20b24f6256488e914320f1482e93d8959223a41e4a61976f2d6e254cb4d93e8a287232c3ae98af228544765a8943715963dd4c099b6b129e41e40a994c32d6e6ce44a986f723f244745d8920b0c9e4d8c93d89591f5e636c5b28caf1efe5eac5dd9903241a4ae47d7907902a649ec4ac850b2dca625472752b9a572319ca19903f2636612cbc782652b394c6eb5b950d19be32bc6bd89591a9e6f7c98d84e131614ae64a792b90ea622d49ea881f261252bc4f492df11924a84d88886334e23e5a9bad7cd2cd95a6e37b988f37d25a6aa86c3df057a59027d7c953129e623c31c86f737d21b6432797cf1f5e3c7c40c950d1ec2176c4069375262e171c9525257a4ae6e546635bc1997e410c90d5b95a4226e54c38507992a649ec4ac9b610dee6fdc4a788cb0eba0cc483c98af2a49606631c9818b1db4f44c974f978e263d82812c9572fa61384150848328fe0fac0278fcf204a0c349398f971c565e22c3cd64b26e13a362358e92ad8b0ffcb6253e7a7ce54ac7469878aa8320ec4a7803b2a821bdc41d8eff036252149fa82ed0b0e6b142e8855f0bce459aaa0d7812fd6156cd7d9454aa4b133ca925baf997e337cd769baeafd3195c31b9904a987530cbf4863136095fa6bf494c324f62564aa0834531da054c1de88cb0eba62bcde057e9afd2681c4a957e9aa8263b44a780b727d163b64a99b6131d9447e05d911eb1db5504a61894f0076232c4a9864f29ba095437b98ed2f066c742c68ee7315e61647c697e8a0f36c747029078a2470934a405541a9861d74aa089532986448c3ae88cb315e49ec4ac833102a66bb4d6796bb247a091c94d9bc11f866c0c4d9919b03ea5c22c10cc6f201a319a8a1c33102a60f3cde0512392a66d84a6188cb300a05644a991230eba62bc93d89590662253c91e952584aa6b8a891c75d119662bc327980522462434a9292f502b2450cc108f51336220044a7883920e200ec8159333122a3c343ec8f632861530e88594c2ae7f34fc6a0953926ce61dc9fa8897112a4e5c1c5855b2e7e5af48e954c3a4f625644ab84e12986603c28598b0b5b34e44d815a078dee623c31c9a06a987254cc1894c2b3134cecbe154c3a4f625644ab980f129e00ec1e093e904aa649ca6e92bf25da3e347a2580f92a6603cc478953301e193cc01940b27d1603e6a7927b26c60564c07875d0c7218dca618caf12b20cc48218b51286e4c74c099b6b16ca347466f8bb112a644748fc920b12ae35ec65f99891a9e) (q (ReplayFast.packedGroup 6 0x387c12c846700760fdc1e798c5335640e40409bb133a262ac18f82f0a4fb6fa44ab83f708ce698c1629acb29725dcc77796c902ae6364327990528fe61d401d8479225a49f412c94852d421ebcbbf8e031f3149f632799050076455c87b90d72d421ebcbbf927cad936fa44ab846735965dcc1fb9a63058a636432786d72d915a8601d83cf2d423e2403d99bf22f60bc472c8364b59751fcbef947f106e6fa44ab847902ae00ec233875d066265b4d12880107a2254c78c9ab7359658a4d39855d0b5a52140c69afb29b66f94936912931563bec27e84f1355e53541b25acba8fe20dc78c9acb37b7428c7655be9a8fe66cc4ac9be937b6458ca3d850934461bdc4a95be9b7b60afc0ab803b08ce6fa4d6d947f33662564ded8953363a193cdf49b0d0c72536c44f88a112a624ac027977308ce00ec0ab82bf08fa0f3ca38947d05163d84c6c8591232e20048d8878323d16c36a3f99b312b26f6c4a99be928fe193c8ca97730076055c15f83cf28e26b4c14598d9361a455cce090f720256b6e36b8259079e66ac04092dab1b31424c6c5be9a8fe66cc4ac883728f6254c3278f1937d2600c2848ecaa8f720dc31b88a10c72536c4005bdbb7b651fc3ae93252df6536adedc65730c651fab4dc89f11425a6ad86d47f12ae24ac32799052fce6c34a7c889f1ec211f4027873137b55a6e3c6872d1ec14dde37c9376b61b51fc4ab9bf133356fa641b86f7311e53e4df49b0cb48b25642859a451dfa68a2b18c1532a625bc416493870abe3c62d89c3bd362551fea3f96312d3651ecd6d86f712a56b6e36b83f712b2196c3689adb253d51eea3d9b25049a5a6ca3f963107ee256432d816b1f964a7c19a8467310e6b8adf5c3cf2cbd613e01796c6b64b254cb18947f2d360fdc4ac865b129e4a7c3e79b24aecf101c69f569b92a65a6cbb3984f12ad5a6e4a98957355658c4a3f9767096a127ca3d816b2d3609344a998a908ce6b8ab4dc953129e1b64bb3890112ae520c3e887cf2bbd5d9e4a996d328f651fc0b5963112b227344ab97670802100c37b969b210a68540da918737d651eca3f8467283604b40b5824d2b4e00ecb1884010806421437b89cd2ede0afcdc9956b363a6ce477c834d03aa4cbcc6c957b297e6754465883b295e4504c5e997ab7d720ecdf589570eba232c8609ae71f756fae75598d8ad37253c37b947b28fe193c0b5963112b227344ab97672d366faca84858d31b6232cd708f60b7d751ecb18947f139a1004201981cad3751fca3d963112b2100420189cd2d6e5a6cb448dc937d54506b18947f121a0cc44f4909928f610042019085295e05ac4e6976722826ce46e481d51e6e62b4c6c9b8125ca3c549ac836f107a67fcbe39497117a54a2d77ced3372558c6b18865b35de4aac37b8952ac6358c4c66947ab09f1b5cc27862f279d6bbeb18947f28f605acd77895708f2697c9bd865b2c86254c7fd86d928fe6bbc4ab847908ce51ecc9e937b339a613a7fdc94f049a0f3cd0a803b2d9e3fec8bf945d26fa04d40cb98e91c454deed77963112b2255ca3d84e131616bbeb18947f21f620eca3d816b08ce232cd77865b0eba254cd5598b70dee2484bb3937b33863eec3c6872935ce6e8cb18947f21f6254cd559ba936496e8edd1894eb5df51ecb1898ccb7470934c4d84a135c558c64a996d312a651fca3d85092c6261bc861563192a651fc233947b043e14244ac963112ae11e4118822902d66e8cd7795a528fe51ec284895912a658c44ab958d08ce087c7fd850d046208b40b58133026a5b64d0a803b079e066492f9bc910763bbc7d1957f265e6722b6cc95328fe51ec28489590a1a253cce6988eb5df394441d9aef2b4e00ec1e794bf334e020407096d91db16bbe286850912b2253cce6988eb39301ecb2f5ba3a8fe51ec28489592c62255c233821f08f21434118816b1d566e8cce499cd311d3aae0248eaaab4b51eca3f850912a65694c3790c2ab4b51fca3d883b2b4a6bbcdaa900b12a61bdcb6096e312ae11e4118816b345a6534781962334e63facd628fb4b29b51eca3f816b043e08c428489592dc6255c23c89530a1a1d2441d900b35de6d5476f95a5345a13e42818229329a51eca3f816b043e08c428489592dc6255c23c89530a1a196c3a4883b20166bbcdaa8edf2b4a68b437b8f1b1f0a4f0c20693c1291662d42ae950928aa4ec496e8fc2a787255c09a89530dee51fca3d850d107608c4116850926764f0c85b594d9ca265342ae9bf928a965367f08957316a10ecca692512bc96fe696e9bf8a4a3042c92858b5920262d486e53c1a3a249429e1cef70aba4b9477750b792a620ec85b5a2db45a255ab60d47f28f614244ac865b2dc6255c48096432dc6254ca3f947b0a1a1d2441d95a52d82482c4ab82a108f205ac9e193c120e63c6cd1e56c18dee255ca3f947b0a12256432d83eb2d816fe69298ef2b47b254c37b850912b2196c7c294af120208a4d1e891d35ee3f0c9d693b11d3640dcdfc93bab5df51fca3d850d0a1225644a7881f20ce6c944a956e3a8f651fc286850912b25b8c3e787d1347a2464a5789591ec26bbac2eda3132116bbed77985caa0b1ee4a825941851e3d12880c6390c6e65da9c0c03b02ae621cdcd9380b0bb196c3a98f612bde61748805b5587a20f0474a5381b5ae69627a1d5393732) (ReplayFast.packedGroup 6 0x5a6acc2cd472022438c6ff5135a66244d29ded1fd1ef548266909208b03331ec90b98f1286544d6914956d1f1748c4bded6b12c5340446a3922aafbb488cab69bffa4525ac4b4dd2311a8e3dec915d0e323f940f666a903ca49b49346a2532da65a48aabefd32d1a7152dea5b922aa41352dc69c521f998e487a8fcd1f9241148169029208a46335e491851ff9af247fa8fecd7923f95d966bd9230b31b35ec8ff4dff9af647f27fbc0892291625645b9894ae6f1544b9b550faa1e2542d77cfcf35dd6d2e84c88ff36956af6d5e8ff6b3d75264cf54dfd9bfa37fab75d86f2dd55f5e6e597d6a5134a244ac582b9b9260aa846d08d12b168666e99a189c2355147078e10b0eb1954c3a595189fe65427c2cf8512a56e76dce8950adf339f4b7c58fd9d0a63f2bf4d7e912a9607ec0f8954b67f073cd9f53f39efa4fca8cfc465233d5c8e0e79722b4cb1984d324ed385763b4ad5fcdc9357d55563b09554b76f6edcc604f7d9eea3df2910ce851cfa48828facacd18e247d4cc65aa7b54e5d94a3f97df12a66c74a7c957aafbf6a9c36c947f2fbe5a6c4a99bff0c9e142cbf04f259e4a5f72d53d76512a66c74327969b28fe1bdc2c992a5354e1ffcabd96292f7a00ec33d985f1f156a9e4a9947f2eca6a9cb4d9b1d2fbe44d4dff850b12a6606432785930dee4a9473a88372fc2427c9de86db0cf619e4cc293332c363b5c3989690b7ff5d94a3f9aa72fbe6ffc4a9864f0b261bdc95290bb2d3620dcaa98f18a26b22bc46188aaa17739d44658843115622cc85d5553aaa65f7abb2d765226a5bbca3f576592a6193c89a947f354e5744bb28f6136ba5a6c37b97f32fbe0f1401d98933712078c0fa949d32565aa4938549da8fe44d4a4e89572fbe5a6c1a2989e9fa3592c7e85135a8fe20d44ab969b12a6193cc3a86f7226a6d84b189a44a26b254ca3f969b12ae5f7c89a850b37ca626cd645135ad360f04a3f895312ae44d4d5b9aa72c5265d441a8f1927260ed492997df09e6157c32797e12da61d7401d908f1f1e045c08a931708e6267cdd88e4ca26b5a6c05689530c9e600c31b98192fc265d4b14947f0b261bdc41a97df06720f0401d908f226a3e2c07580ed342e562c8279393355a4c640d699c109fe0ec41479b153625626e285989b03a607541268153015a0ce41e0803b2de25df47c6940924e64e94afd80e92a294c5e4a985930dee193c4ab884335925d6474d9a7325ba494c7798f05262e62ead60d3d935816a9eb4d947f354e141cbef58bbb1763e7c78d8e50b54f254ca3f9aa735566ffc41a8f19354e254cb4d975535556a9ea3f9aa712ae6efcb4d5bffb7fe3b2ab4dd69b28fe254cd07864f269a44f49a6969b28fe013c9cf94af269a255c241947f2d366d444a98753009e683c8b181532a620994d189abb34b665b41e89a99337d458ea3f969b12a6193c8b1513db56e6e7c41b913d0b261bdcb148f190f861f1c7f49bf737b6639ca3f89530c9e1bdc2c988370a126df49de9912b1cf52bc3a99b5122c63d844ab996d2a6208a470983d124a66c6c7e0926d1e36639aa57c753116a254c32794af1d9e6c8ccf8960d1186232431c8f61344220ac9745a9987a202142679a992bf9458e89e87c722c644f29cfd34d12a651fcd07969b02ae11f49cf875336a265b41e8920b2a6268c4d5d98d9337e1004167833f2321482e4a9864f320e51fad3dc6f725ad644ec8987e534f54d364a9864f28fe683cb4d934d106a1d2488a920b2d3651fc3a49115306667c4b825833ad3651fc3a49115295e60cc4ab98cf2d3651fc4a9962b0c9e683c0ab84f1139a142423c912d08ae1114a8d948932d6435c0d8803521ee49d40c6596b899e4904145996ab06760cc46288cf3079482e78c913d2416157c765855d0f86653c4ab90ab1e3660fc70998030452687a855c9530dee164c32794af292640dc49487e10fbe1a8475790ab26661c648d2583d8e92445441a89530c9e44f490585930dee1f0cc1e8f6123666be480a5907a8f6600aa44c95728fe5a6c3a49115269a193cd0786d70c625224c839157263243dcac38f1b28ee06cc0d78183030a495407f81033762660ac67d69b28fe254c3a491150c9e683c89e98cf22c71f0c7b098029e1354e4dcc8f09298d4c66a6d93191de1673e8bb8fc11e3643dc9f258e7b1ce62ea7fbd4771fee5834ce7569b92a61d74b4d863728fe18e4a6d883710015a6eb4d864f22c61bdcc6d5163b5da458ab4dd69b360a255a8b1d1630076193ca3f97df23ea6adc41b98032c523c64a989649334e157c76592550a0208a408b904f24da592cd57833126e1458e0a9864f30055a6ea3f97df12a65a6c15f8467007651fc8b188a10c6e18e4a6d9be9261a2004a488f610f065472df4dbe912ae5a6cd65864f225a013c15f84670076055cd7494d735b64444ae09a5b2971458edf4895702ae119cb4d91630a126b2c89682bf007611e4a3f9adb23295a6e4a9969b28fe1d7488a947108ae3d8431b8639355a1f0cd66828f25e151c6b4d850937d2255c0ab846700766b2c23c947f08ae6b6c89691958c9e64148ca915721ee435c888c3cf222251c2b4dd47f0eba445441a969b21463b2ab4dd69b12a66fa44ab815728fe193cc3a9acb2ee60fdc2339a63058a636401d84792d925dec93e813528ee06cc0d895212966)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x68ccd6e95f9275a0a3c096880529420f441b28081018e033477981932c960f6c8c450afb54e2554a3584e125f6120c1508f8f21e6697c05b93fd116a42bc8f0980b12aa1384198824d02a604cc219888f2d8e58dc21a80d1019a69e41b284cb09425c4c749580bb54e255412689530caa51ac490833102a641dcc3a980b1dfe6054d7b580b9f86602cd53895512a651ac49093fd0662054c7e193ad27620e0c1ed94a10942592ca68990f339d602e9d693b1301643dc74d953ca3c36a9c4aa84e131615a2e09a968b23c210cac0ad0f73029643e87b990ea9433f0ca5091ad1de543ce97d82a109066a9c4aa84e128d60cc40a9907725fa41d487b826712a643cc28484f534be3b3c43a887727ca161c9d8883b260e3a849b750f3b54e255497d824d2396074c8794ea1826610cc21a8e9327623a6a97dd46b354e255497d850911963b3a97dd46b354e255441d9a8d12a6697c45a92fb1d42248432a92ad27ba699443c88772df13a86d53895509c262c2a35c75d28d55f3e74994a6a8d76a9c7c7895528d6054c12689572f9e0ffc1fe908525fa126427a850106626b8c2358e93010a529aaf2c46f27d55f3ed53895528d6255c27083311f1e09340a983cf34be5f3c24d9ae3343611bc9f593ab044a5d8484790d92bca23944738ea11e3637649ee984caf9f6a9c4aa946b135e255c2709040a8d7255cd53895502a651acbe784b707fe0ff4a3050f392aa054cd778ed3357e02bc87957cf92ae537cd5381cb12a94fae198895502a60934d71846b0076592497e907504ce3894749828f26e26032a35daa712aa255c27098b0adab0cc412681532c926b8c177846b1c49407e41d92bcaa7b4a9c4a998151dea24ac781953d203d69964a989210b0e699435198451de13f1eb5a986f119642fa897d6b11a8e438c90e953f244634849968d33225d57fe41b95feb23720dc3d7991aaa9b24acaa653fd890e4ff27c7cf8f1f8e6a9c4aa88cb0eba5b54a3593eb2f9e100420195dcaf9f3e3c45b8e4ea7d76a9c0e58954a8d71424d134fc79f1e254c7e3946b1242195430488b7340666e43b3863527d622b4be793f8abdb1bf441e95ecaf9f21ac9ee56d582d65b52a35cf8f354e2554a3585090eba689aa35daa7319a25527c7cf8f12a543fe9f690ff28d53e3e7c797cf0eba48544829aa712aa182445b96d30a1243b499356d3b54e25547c792150f725d84b699402a42b48541a28f8f10761d7478b521592a63e3cbe796d312ae1384d5389550c12243445b92150a1243b487c90b8a42b6a9c4aa921525124214a014f8fada6255cd5389551f1e0ffc1fe9085342e12bca015a17b54e25544ab84e12da60cc4d0b9bb109063e3c45b860907fe0ff4842916d0812525c4ab8f8f08126a9c4aa84e12da60cc4d0b9bb107ee18241ff83fd210a4264aaf955b0a026d22a4bc86529ea10ec9ec8437051e525c1c28fc3262a011cc8892a322d1525ea4b84990492472a8b6d16d29ea0a3c1989974b6930a8445b833109c225543ae90b9276e18d431692fd3692120c9518e932e1a10d481b5b49a92e0a3c4319b49326a0f6c1c15037808e3f0ad0bc4f5099642828b6c67712ae6ec424182a122da685c19890f709c23c6c4a99037342e255cdd88483054245b47c783f7116e6a9c4aa81972da60cc4aaf84f50a020ffc1fe90852f924bf40998e931f8611ac8b55037a76219fc81b5975879e3ddad0bc957354e25547c783ff07fa42141fb88b72f9209247e25a33a54668cc7e157c982da42e29fec26727f96ec64ab8f8f116e1824d53895507fe0ff484283310eba4edc97e9bb10a0213d424c97c90cee685abe4cecd29ea0a3c9738e252f9242c4cba5a1792a6255c7c79a17080e10241fb875d25ea242caf988cf120e5a74d538955376213d428083ff07fa421445b93b725fa4eac41d833109c265d48588f431e123a4c37a869f36824ec481b99490c964e0c2e65a179f1e255c69f83f70eba4bd448595f3119e241cb4e9975b54e2554dd8850b19be13d428089571f1e0ffc1fe908507ee1d7445b93b725fa6604316863516ca31ec6a78d1d0662410c6578d2f32ea2f7cd0b826515c253bcc099b7736d65fb4c0c903f010a393466f875d201a2b347bc95912631393663383cf34da5a647bb8389051e544cc4b8e4cb42f6a9c4aa8f8f12ae1d7445b93b707fe0ff484282491f89393690e922324525d948088dff21c6351cb58956d266232fcda4d11535594c66c5298c1243a488c9149765202237fc8718d472d6255b49988cbf222a4c62dd8c9572da6138480b4f8f9f1e0cc4dd8808536916ec64ab96d329bd4c5e0558fd49f1f5b4cd688956a11f255c99d916f026a4212b69daa7039625529c9d409276965d6db7907715c1626e6a790e2b7cb1d74a8050eb9a8e43aada4c49b3691691637a86fd12c94b1e87c92c6ac6334749af5b61aa726e647a189650dea5bfac40c8cf31015aa6421855d328964ae87c9980a93b25540b281d329a1553639988352e055d7ea04975ea4234844aa69b94b71363dcdcb954da22e5532c49c78d307e468abf9d2472079451669789571a8e352469f8d4126ce34cc21f9144a26b488c89a59159de6011cc8a5b5d89064f42aa9c38d0fd13e2e9148f8aac5348c4b1450bba6c63d7a76bcdff20215366a6c957a9e4b4d8c792569ba45a) (ReplayFast.packedGroup 6 0x6a9c4aa80b71f1e256419a824d02a65aec9f48085368603847ce85e128aa157c2ae939d1fb63becb89828b33f6564cbc254cd83625b72c2ec15304ca4364c2e501ba0363dd27f7d011196647f46618feea30f3e3c4a991870eba3e3c4ac8957361e254c32a9aa712aa09340a98901253a18248799939066a1f443e7828f21f2533483a8453088644348429461269257a40f0802f290a4efa83acf8f12b2254cd8786550eba43cc304890132720a3c94e8957066a5334d53895520ea02cc842934b258541d67c7895912a619543ae90f30c122404c9c828f116e4a74432808512ae4eacd2783cf1f1e256419a9aa712aa09340a9907534160d7c87a8fc303ee1114a735485833606529e5d59301c15b7613296dcb61f3e3c4ac8953361e24848615b0f9f1e254cb098f8f12b2254c32a9b0f20864a7419a8cbf1202347465793cb08ae353c69789570ed231ecd538955049a4d8c5ef803b36f20f3ca4283b12795521666f90f316a22d9498e943730266dacbf69819207e486c911948518ce5a64be58d3f1a824d9c9ec843d218a625c998956d2d6248b4918901123fa438c6a48d331a4254fc6618cb32f9a320c63798a52f5662640428ae10156589484357cb98f66a9c5ef8f8f12b2254c32a87692796115c8798b51286e6c3c98e981336d65fb44aa895712024a7419a948518ce5a646579b79303240fc1e78d1d1a9e34bc89a98972d76323cb3e82d9337152161e7803b049a054c17382db05c25214be59ae324e266e41ab812d24da57e4a5198e0acc7406c7bf5135997e410c89a5bfba03648029e5cd2f0ed23e3c4ac89530caa6a9c4aa824d02a64d8c5ef93cb15c26dbcdfd8cdf2cc632fc7e58caf1e5a410c22a8b651ebe604cdbb9b6b2fda606481f890121e6486cd4e8b5131325eacc5298c1266255b478e8d1d010a00ecb2b969b290a319a796cf8f12a66a9c9e59bfb12b2598c8218caf197e337c5709b6f1a5e255c32a8955049a054c9b18bdf36f2595c7968b511ed6604cdb597ed303240fc90d8d1d1202488cd4e9643310e00ec4ab876912aa09340a982e705c222d4a2c927133724eac09694bf1ca22194a51908f2691621e633969b08ce621cd71569bb6de2d447b5981336d65fb48218caf197e31ec6a78b6531325eacc5298c118de5aec9988c832ada5ac4916969b24624d9c80890c523fa5f34bcc90e29e5b3e3c4ac9aa727966fecb2b803b12a61da476f96631076255c32a8955049a054cdff8609120222dc94e90c321e63b34c9c8865353a590c9d587cf08ce0b14d2799b921f23cb493396e49e5b0bc4ac290a90e423cb47ab87930aba65dc99e8efb31fa3c6c3469383210a407c7255bfbb54e6fea8c3c9590f7256b2a42c2e705c25214a2c965f337302041c58364a6e325649b890f2a93b632cdc450f3b30218d44ac8901330218b4cbb5799af323522af2d0f9217141d604281e528714dc63309326acc7256449196629c4b18b4d59571392aa6a249a58eef21ee0994c6891e6b7f7255405b936d2805598eb318958b6630994d984fe7848a3f9ab31c7c52cc56ffe1478609120264e2abcc9590f8a55e289ad21b22693d6e7ad922537fd3fbe871953f26be3522d27c957026610fc7f0546ba3fa40427c7c75d1f1e51ac41d8f169c97392cd27554d8f5e55327c7daa727b5394601d824d02a65f2ca2c94bf033a065c728546b8eba51ac1989aa712aa3e3c12681532c9200ec7f7890137f62554198824d02a6142424d9ae308de5952dfddbfb096e127ca68971335c6099c2358e931c4a4dc483a5bfbb54e3e3c4aa895337f651ac7f78901079e054c83b95e5015e43cc9b09a1521f63bec6e9949d033a06d4cdc90f732b6461c41d855d1f763eccd7350f3b54e25547c7946b099e0cc4126815335c611bcb2a5075851e5252af2c33112aa09340a990f509425794d714fef9fde6a9c4aa8f8f0662054ca35824d20ea142424c9ae308de393a83acfef354e255483a80b3015e420c8795075a8d66a9c19889551f1e054c12689532bda0f3c01d964920ee4bf483a90f52b06099cb5a81d303aa127425392a735c611bc23593eb1d26389448590cb051e0b74cd19add29965f1c2af883b11961734ccd99eaa1e7133c1989aa712aa3e3c0a9824d35c611bc727946ab3d73c54cf54fef899e6a9c4aa8fef0a123e3c0a9946b06620934d71846f1c9d3fbed5398cd12a96feea359aa712aa6fec28488b51c9d6feea359bfb354e25547f780af016622d48418e4e9fdf6a9c4aa81531fdd6feed53895537f61424a3588cb27a96feedfd833121e6133c26250f3b54e255487992fb015e074cd775bfbb54e3e3c4aa9bfb02a612ac24b84df2e265b52dfddaa7319a2552879daa712aa054c7f752fbb54e255497d946b21e602dcdfd946b354e255441d9a8d12a6054cc378fc709561954a6890f7119642fadfddbfb255a24044a98655124220ecd4688cb200a4c1c76f8e6134ca4f74c49855d10e254947dd5bfbb54e62c44aa4fc7b54e63344aa50f3b54e2554126895328d6054c8e5958310765ad49539a8d21e66a9c4aa824d239651ac4a981532b0620ecd468fc6a1e743cc4659bfaa1e751ac19891bb21324c1a97dd46b06626a9c4aa8f8f049a054c27092fb09060a8487980b734be5a2c84290af0a12140427a822527aa22d44369af721b2)) (q (ReplayFast.packedGroup 6 0x6ee2b90d72112a541ae3a5881f1076389440655c7b11643dcb9657ff8bb65ffaaf7c6f72e596d6edad9776a6931f44d5456e9a62a3f4abd9c6f72f655966123815303256456c8a8954a9330b8c941543b92aa4fec93286670dee49dca7f517582a60af402680c5270d672e4aa8959124265ccce593baa6d359eca069368b6e709449f85369973a5934b3d9a6126d159cebe696729c4b22ec7129b72a777199cc015a698c7269a27c2c6df0c625482c1dcb9d307564561239404b117622c4aa56dd86626962c1dd83b36d544be661912ea7bf4a0c7775067903e419c3a9905d27bd4e6e90191f8b5df383c7794e8d84b21b7c0c84f0f83966282d8dccb330e9524eb5a94929eb732fc65992571eb547d663390e6b13b0304c4e552b973a5d8cda995612cfa5caca958f3ea2a32b2c8a8894e9ddb1ebca8f51b998f65fb4b4c930f312e59ec76d90c4b6d7601c7c15b77b146491a9dfd35b19653d6e6618f5aa7ef3484bef96eb24623dec9fb91fca2a73ffc8a951ff9a4647fadfdc6651dcd49866a39260a99f598480090c8ac7f58fccfb91d2a4d70cb4286926ab113510477751ff9a5e48b46998d4923fe4044c4491fcb66b2e74d9a93f523e26984b5350d19a465f7a747d03318cd47b68f6872f10b62212744d35b2f9a5a9c7448e8f21a145166a3907b228958a69969628b14731ecc518f3eadd752dc9169371a0f634bab5fc5d92d7d3cc64aa82471e61430e3e2951ea48b48b4922587598de32fcde09257208669f466192232ada61d28c3ccaf3032461a8eac9590f9e47527c5c9571a5e531c7c55875ad6254fcd535969916e65a2d53cd471a4234cc93056cb9dde59e4b655187b18240fc89a4f8f9f1e25644a99187120267a28c3cf8f12a6584c8c3522b9a6640446a4922aa30f255c8c38f8f12b2254c32a9aa712aa1d744809875253a430cb21833505424dc4b75895726e2461c7c7895912a661d415090c3123a195494e87cf0fa20cd448096431a3a1d7465784831a5e2ec4d53895502a64d8c5ef88b516ca533ca95838b332659148e694b52762337cdfd903310920f6c1f4830915c23d7c56693bf30266ddc7bc9b6b2f565fb4c529599207e46e47768d4f27be53ac5a891f5379e44d469f8d41081210ecd8d91772bee43dc7878e8ca373255c1508483354e25548dc813535dd533e7c7895912a6195494e87d10eba1f3c45a8b6512ae4dc48c3987505420cd448096431a3a32bc2418d2f354e25540a9936317be533c9cd8eff1bb206c401a80472dba6bdc9a09177322a2b8487b82611e366dbc7c28f5f277661dcc099b7720e66dacbf69175054202dc1e083df2afa64341868389063a658a8baccdf20662b347bc97ab314a566481f917521f21824a1d933ca2eb4d044a98bb126c63e3cd538bdf12aa2d44a5f91f508866f3c8ba539ba30e3e3c4ac895330ea430c4ab86551202590c94e83350eba22d4a6793710542244c2419aa712aa3f0c77993a1273652d4a4c884906120bfc78a93bf2cb25ba4cbb93490aba57bcae380af2a123bb49709a44a6933e3c4ac90c312261954480875d354e65dc2ae95ef2b8e542487b9a452692114c97a56599f1e25643e8890112ae46e48399659026a10f472b8eef2bf201ec3018e1d07a241aab75c3cf2dd602041c5999323a24734a5a99fb1f266e4c7f98efb0b5a58cab75c3cf00766b4c7c789591202255c2419aa712aa09340a996eb1f0e3bcca5e82f908de0a3cdff997cadd73e3c4ac8957354e255412681531bae04cc8b996eb1c625b1c8919a029d1b3d0c2e651759a9e44d2b19c83b2e2e65dab74c9012dd2180c14795f92c6645d2a67c9570542120cd53895502a604ccb119b5d373a43648b9855f061243dca678f152a114dc68c38f8f12b2254cc3a82a10caa4a743e783351202590c861875d354e25540a98303060e4e6cb22838724f20afc9b89b5d209e52fc133826108da3a328c3c953230e3e3c4ac892121854986a5b9260a30f3e3c4a996131f1e25644a98655253a0cd48c39b0f079e406cdbc9a9127016de680d8c67079e3e3c4ac9b7920ea337c4a998752086430c48e8655253a0cd465f8d1d0eba32bc8c38b51286e34bc63d9aa712aa09349b18bdf1a9e4bd45b2931d30266dacbf69819207e486c91196bb34a266ec0558ae131325eacc5298c118de4cc489a8c832ada4d9cb5890c5245a5f349188feeb37702141e7803b120219549f480e11f3a20ec7f985e10b72204c41085b128aa4ccccdd8680a0370f3c7c7895936f200ec83a89530caa4a7419a987512ae2404b218d1d0eba32bc8c38b51286e34bcd878c7b17626a9c4aa824d02a64d8c5ef9117116a406c90b93ab302640fc5b29b6b2fda598cbd598a531824f646a79a15291a56342339279025a6d1c14799b91c3a0bf4936807b2b1204d40cc94caa7b3337c8218cbf2436488c998956d2d6248b45b291351a7e35049ec843d268248c480891fd21c635246998d212a7e330c6599259206647d283acf8f12b2254c32a929d230e6c3c83a9aa712aa02dc8c3824d02a64e74a4681e123d54e767c7895912a661d4d5391870caa4a743ae88b512aa255c4809643275661743fe83c1016e430c48e8913066a6c3c0a992f5010a5aec9f4982d272e51542af855d273a3f6c77d971333f668d47e181f729e141d601d87fd0782) (q (ReplayFast.packedGroup 6 0x2544dff895523aa255c8968479299a25644809643353a44dc9d4966b07ba6c2a9ebcd4f159648044a88b652176604c8fc8bdf27ae319c7b9936316a23dfcbd594d32fda337c9ba8d1d230d43ceb5d9a58a6eb2f7cc525187a08632fc6579433207e486c63d8d2f12ae31bcdef918719063b5c69f8d4126ce48ac21f90c526e96c2e0a9824734b2134c26a81f736156ffe8ea895512b26ffc4ab875d21e625440b58901353a590c13294cd21b644b488b966b07a267dab46c95112aa47544ab89592d1a25548ea926b0eba43cab46d4cd1202590cb5d9908a96b25548ea895712b22404b219a9d296947567e593d718ce2f7c565920112a22d9485d981315c245444a794012b22534cbf68caf23aa2d449b199e337be5a3466f91f91ee650cc81f8d2f12ae256468e8901253a4574b219a9d1f6e337c9eb8c6717be2b2c900895116ca42ecc098ae122a2253ca00959129a65fb46578b5126c6678c8fc8f73286640fc637895512b254449eb9ae9057e255c150846712a22554b2b97d93111544663d9657190620ec2338c6f31a6054c4a78caf1a5e255cdcd96bb34a2091cd2c8fc303ee682c4a9818b2ffe5444bc097cd36353ede6a791351a7e35049b3889712a6425480f96e510762474a2a85c910262084db0588988ce5634b5d824734b23f0c77981e503ee47349609888a3ab4f5c4a78959120222dc94e860923aa3edca7a915d34061f44ac2872121be43e485a883b267a3adc8b290952c9d5a364a8895502a65a349eb8c6717be2b2c900895116ca42ecc098ae122a2253ca00959129a65fb46578b5126c6678cdef8ed7208632fc8fc8f73286640fc90d923f18de439c7898cb320b23c74661832d1a5e255c4ac8d1d12025ac4b2196eb217a4f5c6338bdf159648044a88b652176604c5709151129e5004ac894d32fda32bc5a8936333c66f7c76b923f18de439c7898cb320b234bc68e96b1253a410c65f91f91ee650cc81f921b1e3a330c19683bd12aa255c163850d08ce698cd1b990d076e56dc9da8c7b0ff60f846fe83bd071656f26fecdfd298e119c91f97632a2259c4dee54c7a48e40f46908d3324c24724a634dfd88ce0bcc1b2803f006637f4aba50bd9a9e5f7c918903d2022491c8fe90e31a8e34fc6a09367087e528c862976318f60a8424182bd07be664cc97568da7ae2564dff894f0dca0ef4480929d222e3edcb4683bd129e0b1c23390bd1e6a3f0c78187fb33b95a3694e87ff21e53b0e7618950af135e24186511792026a74adc53d792b24f5c32a8952a31b177c8c657bda08632fc90d8959129e48fc638935b24ae48949149869246232bc65997bca7af253c81993d7222e2f7c565920112a22d9485d981323f24d8c4ab895512b22404b2188b50e964eacc2e91512f56534cbf68f3d303231ecb468d2f1a9e4b849ea88cf30594636419918cb05b2f7c565920112a22d9485d981322a25eaca6997ed129e50045708959120245744aa8153197e3474c1688b51202253c2a886e50c12680c9338ee3285d60b65a8923f33c631c49ad98cb372a495cc7b921f244a256445a8901129e60b440f96e7195e67b465990592d625bac918901123fa438c6a38d3f1a824d9c7a193f52946225c9cc96bf0ee20964b9b568d929e25641de881f2dce47549a4968d116a253c2a886e50c1242d4d089a0321f26b0ccee568d92a20b1c4aa895708ce68dc28695bd352e079479855bd92a2255423395bd37365a329ebc95927ae19544a953d792ae25549eb929d066a255c9c482bf129e402c23393c707f65a3c81953d78e9625444ac890127aa054cb2187890f164a7419a895109060a844a794b520660af49eb957d07be664c78a83870b9664bc87b90d8acc724acb8d538d8c2624ac44688cb27195bd64a88b652de93fbe210841f239d66eeab68f1d1a3a4fda91fc95126c62d945a88bdf247d3b5e65f9043266164a6c00922d32523b5a83acd3f1a824d9cbc08897203e4e0687b9af69daf5d948718ed6a8e72d94a398950ab8b4d8cdd95929ac623522b7ad3632de95a9665f96a4ac53491cb14535db00618dc9ae522baada3c7468e97deac5340f4bef5b35b0ee3a1cd9a573f9a7e35049b3973f112e211c95e57df9a425f7cb1496eb20f648c4697922a9faf134c7eb5513b6a65584a89992909a6572cbd8812b2b896f764aa850d1e615736a7595ccb0d71204c3557bda0b25ef2dcec951009e09941f58153373a5334dee966ab3d3256448099e8b6f3255c150848322e55afeb5f894ea6f3193c350861326f15afe2be96bea25f32ccc42956d197e410c89754cd82a6533282cccbf20864162dacc74b36b15eee7e197bab11f3d84c47501b8e965952a5ac951009e0994dde94b4a28b54fcc00922d2eca40446ff90e31a3a4512cc2d7651a3a5ac4cc25123a2462552d87c6390eae2292d41d249350562168219884a24757d4bf25057a0864872d52c6f7354a5984bac535d8c72427ac6ac95711966352b7ed6fd26b95c6e4ab888d2e3554e6ae39724a60b20dc9825b999a7e3504dcc953926ce225cd229056a3a318048e856c7910e2224d229838b7f7198cdfd4e319f0a2552a39d15128e55d3eba78954ac672554aa7938ab727679c7774f919f220ef41db5929aac264a4a894f9383da0774a1251d18c5a6d9addcc8cb11554b4e969874b375a) (ReplayFast.packedGroup 6 0x48044a88b652176604c7e58b9d333e5fb45d28ae122a2253ca0095c5299e4d8c5a8943518e2634c9039599372e32fc821921b1a3a32bcde78ed7244a2554b5d946d1a5e255c28683bd1a9e2ec4da1958118f65ef49ad8d3f1a824d9c6598897218a330c82c98dd248658a28ffccdf23ea59b4ab6922b300234848ff8d4f1a665a94dcd92612fd650345d88e8f1e7d56061de9b43048e5aec1508483057a0f7c8ba992f0716020cac092990116382c777934b27a5533e68e895312b22f7c565920112a22d9485d98131f962e74ccf97ed240e2e948a8894f2b8a56644aa8d2f12ae533c63d949d319655fc4ac946d12aa253c28688b7216a42e4316941912aa51b45ef8acb240225445b290bb30263f2c5ce999f2fda2e948a8894f2b8a481cacc94cf293a31ec65f8caf20866edc90d8ed7244a0cb428688b712b242e43168d4f0a0a13ec4ab83a9107641ac3ae9ab318ce57cc97a880d2b3631bc4678813104223dcd179661348a2594bfb96ff1e0e32cc78a905923a60e147c5557f99be40cc41d8c672ffe55fc6379187195e320c6a796e510262084a395419a83256b2a67c94f299e2554a36850d129e22dc4ac875d29d642e4af99a2f0c5a6accacd546d9a3a51b466f8bdf159648044a88b652176604c7e58b9d333e5fb45d28ae122a2253ca0095c51e622d449b1987f18e2634c8fa92572ada34bcb5892072b326e5c65f9b95243e3c749b48955048e254c0a9914b21ee584cb368d211a66498469f8d4126ce225c80f4f3192a63474798961328da337c5ef8acb240225445b290bb30263f2c5ce999f2fda2e948a8894f2b8a481cacc949d2066319cde08c7b18de320c41d97ff12aa34bc65798c11dae66ec657894f2066319c6378c8310765ffc565920112a22d9485d9813333e5fb4c658cdf1a5e255c6a796e510262084a3959bb997e66ecbee958f2cd951ce5d894731d1232ccdcc98749e63253ca3694cf92b2549cb7290b510761d743e787d110262084cb4878b119e2314a2a85dd299d51b668e8acb12a22f7c7e5920116ca42ec5ce8ba522a2253cae2946d247e31c4c09999f2fda481cacc98d3372e25540a99369048e452c87b89571e62353c4a98cbf1a5e3d6c4a8946d12ae4da44a9895502a6091c8a590512e9e0a84241961307be0af413396bb077a0cb4da1992f352e518c1c584d525324fc4bd7819b06193d6e63d972d26b66e5490f9613129e32bc821883b1eb65ffc9fa546da8da584c4a9546d929e2f7c565920112a22d9485d98131f962e74ccf97ed240e2e948a895c52b3232fc6978959195e410c81f921b28da31ec41d98cb214e255c4a893691e61429e6a788b70eba6604455906b25ea18b4467895318ce6accbff8c6f2b36203447b88fb2cc2204ca2a9a452fee5cb49fa8d1d1eb53cc616389551e62119cd1b546d92a24da44ab895928da1d7445b9981115618b43c5895335662564af9894f345e566a9b4c9532c262f7c565920112a22d9485d98131f962e74ccf97ed174a2b848a8894f280257149b4936312aa2ec4a39895316a2429c63898d32d1a47d492b92072b326e5c65f9b95243e337cab68f1d135634bc4ab966d337660046a7958d08ce4d2ca2095b523fe075cb528bc731455a36565895117be3f2c9008b6521762e745d28ae122a2253ca0095c526d24d8c4aa8bb128e6254c5a890a718e2604cccf97ed240e5664c699b97197e5a3463d935b372a487c68e9257244a054c6979613107632bcbff90431966330c82c936d1a9e5ef49fb93f5207a6984dbb568d92aa255c4a996132d1968be41d92f5119e68baa36c3bd368654344aa83df28da0af424182a102d656348e495cf346e5d3cab2845f28965cc474997ef325e136ca0e536996ca45445ef8acb2402254485d98131f962e74ccf97ed240e2e944a98bb117764da4acc9547207e584c657549d98f652728fac94f1e2640cc8fa536d9a5e5ac47e583bd36860cb48218caf12aa4db45d889530392071c4d5894f28022b845ce8bdf16ca254465f895715964724ac6934b2aca5cf49c9939104c2099cbc0979d24c234cc690903d248e628ca9b9b7f26e5551e68e89532a8e25444aa8fa512ae25549b6815312a607240e389ab08ce388cd1b9575204660ac0199391033606540ef812b03ba584ca5a4fa5916e25644a8815312a6071cb5a894f065a42d43ae883b21724bd4af9862d0c8a190c467997721325984a2a8fa50abe0a2c9a595653055551eb09894f19be3f2c5b2915112a22b2c90090bb173a2e945ef8bb117764da4a3989533026667cbf68cbf1a5e32bc821921b2446551c65f9043243632bc4a78cdf12b225447e5895502a62d948a88acb240242ec5ce8ba517be2ec45dd936912a6604cccf97ed1a5e255c24195b51a9e419c6338c6f37be5c3c89a8e8720e9551e63d98c1206620ec3ae97ff1dae319c7f9956d18de204c41096b119063a24b368d211a664984dccd3f50b0e6e62adac1c703923f3c4a8894f02a626ac2338e232b1a56d4aba9689006601341109547209e52c441d9bbd27fa06bc2049451297a5a4c7eb93f0ad1b0ef4da1936d12a2054c0e382a109065a3ca8683df253208841c590d9325d52d61969b02ae1f32bc4a798d32e1e3b5cbee93f510765ffaa36c26709ca51b27e5cfcb12b219544a94fcb9f9652d4b469bff27ae)))) (q (q (ReplayFast.packedGroup 6 0x4f7e8858954b32318e431b99911de26ab477e828f27bd664677c85910f8e19947778ff734695f4e4aa8f6110861bdc2c997e5228e39f42ae99950b4e175a8fac9512aa60cc44ab9a9f324e47d4a6b97d307d60a84cc88483009e3f3c87498eca3eb47d44ab89512aa637b4de751f592ae554c4a88ded19be649c8fa89cd095a0ff4aa7955312ae34746a78caf12a24d8c5659201173a480c5b290bb333e2e94821833109c26a7c65f939b099e442c5a88f7f30764834c0c903f2436488cdd990f317b96ece63d8caf12a24d8c65f8d2f12ae6eccc608ed72ada64a4b58966d245a4d6ccc28d3f080e473c1c58bb1366947d663d8caf12ae25443ae8cdf159648045ce920316ca42ecccf89532086554c1989a9f197e4e6c2678d2f129e6b448e18f3917ba5ab45d8920d30322d44d2e96f5207e630490d8ed72ada3c74c10966d3252353c8969b9b34b1553e4aa954f322943cea6690f2b043253c744982119056f3e4a788190eba3fca6f6d6f1224a12b488f9272a24b6b44d0cda192f855e567ff9794a7f7253c40c89512aa625543ae81cb12ae1384c8a99272d7602f405c954f33ee0cc4939933b053e5334a23595f87ee657ac9ec7b911fe527a883c95528fe25427e5c50b1dd9554eaa98fcb341e254ab54c95911ee24448aa54c9ad5e5322ad6db4334b1643e42197feab8b2e744a88acb24022d9485d8ba522a257129e8c95109064f44c8790d8aaa7554c4ac8fcb0f6656b44a95553aaa6254c7e5895912461f148ac95b1106e2002af2c8b72bc9554e4a9895112aa3f2c12381530b262564491884312aa1f148ac95532d6a5aa4a12555392b2248c3e290c91c8e426439695972aa6441ad60cd3f1a824d9cd604f259e4a2542cafc2bf32bd3aae05e8eaa9d1f3a3cdef4fcb9f96584c4a94ee987d6013c15f8ee8a89762e4a2554cfb7363bca7e5cfcb12ae533c4a986f712b2199cc9e93fb12b2255c7e594cf327a25444a9912512b23f2ca6790cd12ae64f49db8952a24b5aeca669124a7f76734877593d92a2254c37b866707c60ef4196967f368664f49fd90ef02b249b4a1d812b1de6011494d904f08da11ac07e8decb27b2544935910b2d76533477954cfa99e584c4a954cf9a3a410c657894f28022d948a88ae1159648044a890bb30263f2ca3f8b9d333e2e9465f8d2f12ae2564a678bdd240e5fb4ae29599207e486cc9e8b5126c661fc6389bcf1dae48948fa8d1d2e7e25447e58d1d299e64f44ab895912a6119c0ab9b9b077a6d0c196894f0cce1bdcbd99265113a227c45090891f863bccd2c95b91e024264b039199051e6bacabe891d12265a1c75c8ed136b649c484a93951dea1eac770803f13b6463ab9fcd4f12a625447e5947f195e2b2c4a7940124022d9485d8b9d174a2b848a894cf17ba5714c099207333e5fb4acc903f327a4d8c5a8987f18e26f3c4ac9043197e486c76b92252e7e3c4c8738c67103e5b349a493bb0f9e3d828faccdf23ea55b4b3696b12fbe34846a78d333736498469f8d41087e44944a9593d929e3f2c4ac92a912a5533e8218caf129e3f2ca008b6522a22b84565920112a242ecc09947f173a667c5d291f9197e34bc4ac94cf16a26c249b1815330764834acc903f243664f46a79a6712a6410c65f8caf15c225447e5947f129e500456594cf361248045b290bb30262e74ccf91f9174a45449b1983b241a566481f921b12ae5604c608ed7244a31ec1de9b4312b264f46a7815316a25cfc9ad91f72ac25764be690b9190618dc31c8c6f2c5e319ad33ccdf34ce319c6379bdf1dae44d49158d3f1a8259b4a5191f5339a53a48fb5a67b5ca22d43a9881f361e18dcba34de7b39a4494a74d5d9217147deb958bb123ed5cfeaf786f7065a32bc697895712b232cc82c96b1245a48c48089b2b23fa5cfca7457af82a653c40d881292f5e3bbc021982ab27b2544b5d89573736254cc9e9124b1730fecc5c5125929e6cac33395272dca1d74ce68335102652aca9791990daa44946f3593d88ce6e6c23c96bb233e0b1c28683bd065a64f4d339a37076e4ed47799a5907c2518cafb90f12f4200cc0ef95512ae9533e4ac8fcb129e4aa44a94fcb9a3a3f2cb0989529f9725447e594cf21362554b5d8957299a3f0c6f58cdf12b2505c6a78acb24022d9485d8b9d174a2f7c9b18b511efe59340a99813333e5fb4903894f2066595c63395273416461c19a828d09064baad98c95102a66cc4aa796889bd72554123815304ca5bc4a1283bd25324d2aa0bc95712a22554866815308f256343ae941708a6512cc5cc135038e62e2a25d54f1d563bbaa0bc95512a209944ab963327160fec09a81c72582505c0718fe1289637ac8a580ef1f86079c0f681ef238258fc77983d11cae50e284dc95912ae533c84d8955219a254c9dbc94f12a2099445b875d216a549c9db8edf27561f3c7ed90f9264e3ffc77d90472b1a3c6cda28eeea1372544a67895312b2570c45b90b9213618b431a941912aa2544a6782650182408c28284fb07c6255c1de832d219a59fc3ae9b4327563b0c8e9929901f6254479d90c7026a3bcca0496f6a99f254cb098bdf159648044a88b652176604c7e58b9d333e5fb45d28ae122a2253ca0095c5299e4d8c5a8943518e2634c9039599372e347465f8d2f195e410cde7921b1dae48948ff8bdf1596) (ReplayFast.packedGroup 6 0x2034a2493913266400abb1daed1bcd6f064aa8bdf0a165714bf68ded19be40ccb2b949d30d220ec3ae8c672a4e32bcd289a1d285a6f046379bdf0f9e4dccaf28c831dae2d44b5d956d2ff661fcb3e8d1d1e3a3a24bb196b12cda5a9492258a5b6c6142c0e598a0a4234834c0c4dedafda481cc0c5b89b712554c0e595530662255caa98ded129e4844c5294f937121d7441d95532aae1f0caf29b892aa6253cc528fcb1076142ca288c67242253e43ae95570f86623c5ef8cdf195e2b2c900954f15c2253ca008f2530262d947bc959129a647e490797ed303240fc4a8936316a247bcb5d91b920ae678c6378d4f18f6410c68e942117625e3ac52d21137121d7441d955312ae138480b8acb2402553c570894f28023c94c098b651ef25644a6991f912a251fc5ef97ed241a606468e9043197e353c63d95530a164d6ca288cdf195e319c81f921b244662948715211aaa6255c26792112a9e253c41d875d3712556c2c998812aa62b2c9008ae128023c94c098b651ef25644a6989511a9e31ec8fc95570a163f2c1988ff328a244543e18cdf1bc632bc4098c6726c66d84907983b303240fcc959b8912a2054caa98331099e1d747b0998121725764de7592b97be5714c60992b129e553ca0095c518de320c82b9553099e66644a89363195e2e745b28ae11a5e2b2c5a896bb2ff650d4b3e8e89374a5d8c68e98853506488cab6932d33094846198989eaab7554c2678acb2402553c570894f28023c94c098b651ef25644a698d4f18f647e44ab8cbf09c20cc4821955b202e347466f935b1c8a51446579a51343a319c9b9920f3076606481f921b2446438cae29b0925de2f7a9adc50b1e2d6e263ae954f1076253c565920115c25004792981316ca3de4ac894d312a2353c63d91f92aa6255c4aa8bdd36c60cc437b95c52fda2e747c298cb241a60645a89b8926c650d49ad92112fca32bc72284cf20ae32ccc42992918f62b2c900954f15c2253ca008f2530262d947bc959129a62f74bf69b632b8a632c4aa8f8516a22e744a89363286a4d6c90897e5195e32ccc4291f9241a6064dc490572aa6133c7228957324e20ecbff95ef27ea0cc43ae8d4f371e6b24d5b97d30abe15741da931f2d724f7adc7cd2f20b26e3ac94d89f2d6a5f8496892773252164c801935cb253554c5d884cf195e25449b18b5116ca253caa7940115c234bc5658cbf20b2410cd289a1d19863c74c9497eb207a00e4923926f31454f7ec159990a63f2554a9098030b52198c84f57e592aa1bdc41d97190f761edc7b097e52a4239f42ae931f33295336a668950aa9f553caa9895712a24f7c4aa978912ae554caa7833112a26864dec53df8396537c1fe83ff30396866c9396f134320ff425b911eb43313842679a190989641612396e1289e01f4a7b512fa42244baaa7c9532f12554ccd789572a9e0ec4c8293df219a4edac82c9572aa65e24aa783b121866a7c4a884b1093664144aa93fb21e5553ebc49553335e1d74aa793df330218d43168fdb1076555aaa7d7892aa666bc3ae895312a212c424d8957129e649caa790c3106a1f141de850b2de22554c9e93770cce527ccc8880d2a16229447b9104aa9f255c4a89553324e5e2425984af2892447caa7990592ae554cd4f89512f121d74258849b129e53148799bd992a66734bd9511fade2447c7775821906a5abc4004ded899e627abc4d5532f1237b44ab84e13161458641088b322c15e26bc4982112aa253cdec895312a2253c4ab98211bda5bc4c829788b7b36f643278952b20b2554327990529f23d8477e9a28af1360844aa947f12a16086aa9833112aa255c6f69553099e627cb5a98210eba254cbc489571bda554c267989f12a20744b78927322495e2688a951f0f863d84c01582192ae37b4aa984cf313e25440e881cf09c26f1c8138d1d1a9e0ff493990e92de20124c108fcf09060fac1509b5d2f11608666f90432aa632fc3ae894f12a25ad48309363159648045ce9203263a5cd45d28b5116ca3dfcc1d9a5d17ba481cacc8bb12dea254c63d949d3196608490d921124463b5cab69aed367937b66f695530a166cec284875d23ea26bc92499fd2a3e1f0c87c9980a493255c4a8947f322a02f492450e3997e32bc6978957376e31bc76b8c832ada5ac49169765202237fc8718d471a9234fc6a093671a6610fc8629672a4934334cd45b3b92a2554c6f69b3b1f96142c41a951f02a609943ae833112ae4924cb6899f340206b43f19abcb67725446f6815304ca255ca6695530a161d741988501135e6cecb5d8950b67749244a8899f09c26cecb3b8fc307ba473ca4d84111fa26af2a10d42119666214ab69144a49325444ab94cd2aa609940a990d93676201478b9a0192ae2544a669a012aa545166979223228a5ac4924922d35825e32d00c4cf295537b64a9895123ea253c4aa947f0c9e37b4decc95533fa547cdec99049bdb2544aa98ded12ad496e31c925aafd75fac9149765202237fc8718d471a3a5ac2b49d693340204ac10151f592a647d4c769553129e3bb43ae833112a2133c4ab9bb30a12111422c912d2d5a4a6ca55996cb76747d4c7695532a3e1f0c3ae99fd1dda0cc44a884cf12ae5f4ca66996d379e43e4cc05bcf92a25aeca5557d3929e547c3e199fd2fa56e3edc79984b1db25444ab8ded2aa5)) (q (ReplayFast.packedGroup 6 0x646c4ab95533062133c0e58331313d646eaa7894f3236255caa9983129ae54342678955356e3df44aa98a134525ad477b97e1300616a42d1863729b2427a7becf7d2d6a0cc4c4f4f7d92aa20dcbf098030b5218dc7b4550db062253caa9895709c25434c5896acaa1b60c44ab955309c262c4a868acb2402253caa7940115c23c94c098b511efa60c44ab8d1d3236554c198904309c2535c89091f91a5e25545ee91072fda6c2490684cf202e5664d51987f195e57bc7229a1caa1b60c4c8d950d12ae554cb8f93a112a1443e1a2910eb06360c4c8d89512a9e253caa9850912aa1bdc2838e7d2d5a6e6cd63859328f620dc8a3980320064542d63d553099e0afc4ab847707ee535c4a784e106620a84d6392411c56511c0199a59201e396ccbc51518cc63da2aa1c6f72a8560c6aa998310a165b948a8991b2aa6133c4ab954f0b26253c41d895102a64f4440c833109066254a5593812b994546c188d1d208632fc4a795530a165b9440c8e450662337c2679a51343a253c40f8c6715964804aa7940115c23c94c0991f916ca45449b997ab241e1d7497a8819195e20ecbff88131042646c4ab89510906554c697815320ea62544558bb1119e5e4488d99032866655491192292eca40446ff921f2d6255b49989bdf2cf6612c5ef923b25de2d42c18cbdd159648044a7954f28022b8479298132aa660c45ce999f2fda481c4aa8f8516a26c24acc84cf32364484697904306626bc4657912528a6449466f9af1195e255cc8d904317ba2b2c900894f2a9e50045708f253026554cc188b9d333e5fb490389551f0a2d44d84959929ae448469796b52f86600cc3f8ef70c6e634c41d8d1d312e4874a28922318ce671cad498852ada58c4a9f8cc3363e32faa29d9991a3a61fcaf7ccdf31a6625c90e922319be57bc41d945330ee319c91499c72b525d94c429434a24b6bc4c8d95530662253cc1884cf057a0f7c1de84f309fe6d0cd0e9125095a6de44a8512587be0af44ab82a12aa6535cd68912503a2254487484831cb96de64ab82a109c2133c241992f025604ccdbc84391c6e07fccd6807d27e265649395af1aa9e5f944a75aa390322554b5a97c330066a8c77b9af0a743120c1ef82bd05420cc427094d72742664c700838724e643a472ed92f009a6d7273ed5530a0e6bb2c3fc95116ca61fab18d801245a5d948088dff2c62626ab93c9552bea5c9c73e8e850c6e4acaa1ad56d286a4042c3fd36330fd60be633982ea21f255c24183df054213848878e2b09060af49d099931cb9646ec8d89572aa66e242679bc786626f1ac8dc94f323620ecaa99b890a122554a2986f712a23a444ab9553099e0fdcac6833135a24904a76995d059605bc12c9b9b08ce00cc8448e451ca66962c8dc9572aa66e241fb85072e3d3a464a7954f2fc9584628598b0afa3255428581530396091cbe8988ca86b5ac490f8dfe9ecb3d94a1a8c712c213a2e7458e91323555a61e682572ad155461a381c92aa14eee9dd8954afaf374c0ad97d6a177480485d8950a9df2544db794eeb1373524c4d598d9a8e6632822cd472089487e6a3989aa49f348492758d398e2634abd4cd4f2f515d966a79764a463353c91851fb9a9e47ea81fd03f243d63dec7b921aae175c2c90d521db1ee4872a69d70b24393df67be94d2af575eaca695711ae2261c2d26da4d129d6176c2e89509c0f0ffc703539387724e4a8a9d15312b1586ea96961ab2bf1424caf5663acc6255a9bcc92b26f13e167c28954b13b142cc4e5b5db6ba2542d3dda7b12a960ae6e5982ab2a31204ca85b8992a26e247bc901d26ed48de2ad93f4a03b40744a7923712461954c2387cb336d4dde4a78f7912a26e249bb98692aa6549c47187cf06626ca4b2b9b632bca53c60a984cf34a2687493296bb34b249b4a788039292a07d4cec53779ef22544aa9894f36c6142ca3f89570396537c1fe83ff2aca091c8e54f79b71225447bc901d129e430caa795530cce442c37b9ac926ee64f4db8855d24ca0ce426797b303965aec708875d1f9a4bd4b769aa51e0a6fccdd64f79973a6e2456592012a9e2b844a794011e4a604c5b28f792b22534c4a88d4f18f6554c6979bc12ec62f7cae297ed1bda632ca4e91f32ec6554c4aa81cb378225444ab94df07fa0ffcab28247239547ce66f90332cae61a441d875d18ce5ffca938caf285a0cc463787cf099e694464195e5343a34749b98b5123e6571c74493f5225d4076861955312aa072c285895729be0ff41ff9565048e472abd9dac90aba4ddc37b86670b26210cbd990630c6e4074d5292ff1dce4bd2bb1db8912a2554c33386f736e25d8c4ab89512aa66e2488586670dee6dc41989bc12f0e133c7228f1103965aeca6f83fd35fe567413082672f9e61a44a757cfb686696494d97af08d601f4be74f11929e6e2437b86672f66418cc0f86370c721b8441d875d1fb6203478892f5102625948008e80aec76734d7696e53006625485c5bc1997e2e74dc48acb2402553c570894f28023c94c098b651ef25644a6989511a9e31ecaa98d2f093612c4de09553371212cc24d89510cce442c37b9b7124ca5b84bb195533712255c4a8910b0966199c37b9b7109364994b7099270a164f8c83186390c6e553c4a795531c8a12cc25784b10936255cc34883b0eba0ec41da8fdb2b5a) (q (ReplayFast.packedGroup 6 0x3fe64ac89530b26554cb7d87331086430c7fc832d2d220ef41c695b92b2e3bc48a98fff1fee582acd9d9b312a6554cbca895922565d6cbca895912a666cc2c99553129e255412395ed106e65c43e296b52b62566cb54942510195d6ebad9970a25725644a985932aa6253c37b8e7528be5dd43339b270f9a1f2c47b9a692256577aa12c9511026054ca1290f70ba21774cb29660ae071eccb819336b6cf2174db35795b3665e54df099b32f2a6c744aa5be1aaa6232cdf05b1d929e552caa996e51c9e6f94d8e8950af2b66cc19c84cf129e254c2c995531256232c9c6884312a25e54c72990f0dee6b24b7695e30abe1784782955311960ef4d4b95ad24da00e4c0b91670eba5c52c87c951321e54e2c72c3bd2f2a253c4a989510672133caa998e50dee199cd6497b331aa49dc2af9531324e60ac3ae99912a0163964a7895312a2554c465892b12aa142cc8798e4af2b5bbc4a75123929e552c4a9955312562544b7d88cb271a1ccc42195d122465e540e58153321e3e9cb488f9b0c2a616cca395e7237966ceaa999b3116e393acd9d9b322426a3c6578b5120866c7c4ac8cbf15964804b3a8b9d24062b844a794011e4a667c9cd95531e7a6c7c1969b2133666a3c6578acb129e50045709675173a2d449f98f6d208632fc90092031e4a667c4a9939b2aa66d64633920f1a3a25449b19b6b28666f7ccaa8ed7244a4e8482c95a930da48f491f4f3d99be6c048198bdf18ce6c24bf68f3d30fe50ccb8859b3b51e32bc565894f28022b84b3a8b9d16a24fcc7b69043363e256465f920124063c94ccf955320f64e6c4a8936336d64844caa99b3363e6c84d478d1d2cea554cdac8c67065a0ef46578cbf20862b2c9008b9d2736480c570894f28023c94ccf8b5127e63db44a8936336d64844caa8c7b12a663049b58ed7244a4e8482c93bf2f4648fcab0923d2b5966ced80903317be319cd84987f23724efc76b8d1d20b248949265b21929e2b2ca008ae12cea6c22d47db1f2c26254ac47c331099e554c4a788cb0eba623c7029507351e6c82c47c331099e5844d90d5531c8a393cdac9b20b0db1d74aa99b592caa3914d90c46f34a25accd2c561192aa253c4a9883b2ffe1d74aa988cb30d24d6cc58986f2c222542b10c1cb2c416c7eaa99b1f116e393ac72c95502a66392de1d86f1242405ad8fc95112a6554c4a78e4f37ca0cc423796b925365f44bf298d1899e39147efda5134b15f46aa99be52d72393c459894f12a620ecbff875d25ea0cc4af688cb12a2072cc7b98692e324a449ad8f170f765864b1683ab31165f44ae390f71fbe5c947f5986f122a0de49cb98d0b1ef1d7419895531c9e2544c4a84cf1c8a56b47f958e5ab8e6394b92570b997e410cb85912131ed6c76b5c9894b1e355b4c78509795962d9485d5675929e59d4aa9909712a6193cd8e9b1f378618e4d9057e7a1ee0994bf35bc3b60a554ad8fdb1f2cea425c4a99379129e554cabc989d378661b29bcc94f29f2554cd8e957b356e4de4c4790950f86545ad8fc94f2aa659d470290970eba6f2cd8f999b37e266ccabc98a512a5605e18a8039302d425eb3a947f12a16e269989b88b1e33c74b18570b98f65c2cc7b98f126d56f9e63d97a737cd5eee1f597bb212d59d63ae967512a6554ccf4964112aa20ecdf28e4f2d722544cc598951009662e4aa82650a160304cc59b8b229a074ca04567592a6253c40c955333d25904df296e52d7259d2b20d55312a65904cf4595b9dae5e8ccad564192aa5904285895102a65baab20d553129e254c41d97ff11962544b20955312a625444aa815329e21d749a38ff3312a5952b20d61112aa61bcc58561192aa62c4ae384e12e495baeaa9883b0eba25444028f17312a393aa5bd4b724125baaa78d553129e254c4a8883b2ffe53c4465953912a253c44aa986f2c2153c6aa9895333f24d1c4aa83bd06622404a7857a98bb6155ca2a553992aa142c7879538b1cb6394c2a51fba45255b48fd5b89a44655b4926510f9a3a41eca5b91fbad625baebb2921f1bfe4042868d0d11a3a41ecb7591faaa9f0ef41e88f68b2b755b46618f1d32b551ae68e907b296e4824a35595baa7e58c28fdd21f249e47eaa6bd801245a48c480891fd20f6487aad4d9c72b514ef668e907b27795c4683d98d3312e40fc998956d1e3a48a4918901123fa487cc00953f19865e8cce38c67116a406a9d0cd1d20f64936b5894b728d5631ebcb93bf98f64efaa35d231243e51aa9ded4b7241248c490f93bca49749ccc465553aaa6254a8dec955068a142cc7291bca48f34bc6578d1d208654fc9af8cbf376e491c76b924b318e4934b58922d31364e82df3dbe731e25c42a69d04329a545864859160b2375134779555392a2255caa9991b29ae66bc23c958d07ee49046e482cb32b546d68da816b2775535e4a894d7129e553c887991b2a4e1f3c3e895e502a661a441d96572dca6e24aa98331099e6944d0e98952d763bcca75803928aa1784aeb51fba3f6350cbd49010a7435ea48fd9010a9af443cc8d8955339a4eea887d10f2aa6255cddf8950a21f554c4ab910f0a166e24a6b93a107fe5a3a9d0d553221e142cc2a8956a21f554cc8d954f129e2554dc497b312a20af44ab910f07be12bc9d09640afaf5f5c777591bb23660c44ab955307ee13841989026b237) (ReplayFast.packedGroup 6 0x32bcdae9bdf2b5234b476b90591e3a443aa83d09715964804b3a8b9d2406496c5ee9207333e5fb4d2a955312a6253c5b296ad16a23dfcc0395991bb6377c4a8926d0256133c63d88cb0eba6b3c1988e05360a5e0cba298cb2a0e62bcb5c8c67195e471c746970729fe4dacc60803304ae534ca41986b333620d4aa7855f332204bcb6294671f7a1994dc2586b95964804b3a8b9d2406425cccf97ed34aa2d947bf98073182554cadd8ed7176247c4b5393bf20b23c74c358d2d221d520eaa99acf11661d74465950725ea38144a789530cce3f6c7df9405290646a447b92aea353554c4a79b2b235161ae4a88ddf1bb6375cce8986b1fdd630ed83943b3186496c4a9894f2d5a3c0c0958ddb1bbe254493692a937f63882c61db0728764f46781894f12a6496cb5695530256376c6ef895124da4aa471086f711966c1441d901f2d724304dae93d10542138418498c29c43254c37b894f2aa6232c3ae9b051076407cb5c8e21218253fc3c692d10abe5ad48109ad0a4b7253c4a995432d762542a1ddb0712a269ce4aa96bb33f2554aba2d553129e232c3ae9291360a62bcb1696b90af23a34ba291c6b7f7254c37b894f2aa6232cd6498d537f6120cb5c9a72a553253c6ef8ddb12a64aa4b5d812b24da50eadfdc8a337f643bad83d55333f2254caa99b0724b62564a2f87d10f9e3d84d82584381066664d1a97c2a4b7496cc21920f12a2554cb3a8953360e48f4cd988cb0eba0cc4d82978337c262bcb7883bd2d665f64cc88ef3039e666292ddb0724b6483ac21c9532aa6483cd83923d129e232c3ae83312dde5e0cdf098af30860ef485295aca41f2544d8399b327370cc49b195532cea254c91e8acb24022e749018b511eea667c9cd88cb0eba3814d829783379662bc5b296b918ce4a6c7bf920f37ae6daca1999232aa66c14b5c88cb0eba62bc94d9741369a63dac91d77536ea5c2cc918fc32aa66b3c459875d37966c1470288cb129e254c40c92911e3e67dc4068f612a5a59dc41c882d0af24524a028f15205640bc7fe5923995e6964a559b53353e0a34696910919be5d1c402995b324631eacadd043197e4dacddb995aaa93072c26799992a925882d83d67512aa66ccaa9875d360e37ac4a881531c9e6f94dac846f2bb2565426781cb2e820cc4ccc996d1de60f44a265595b366554c4ac9971218656547954debb60e32bc56592012cea2e749018b511eea667c5ef97ed240e2554cd99553197e4334821895126c6054c7279b5929ae57646338fc3286637accaa8cdf312a2d947bf980737be3b5cab68f1d373a34b49d05b9daaa66e741979b30b12b0fac0a995531c9e57643ae8953099e0cc4c4a967734b2648c40254d792aa054caa98e4f2bb23f0c866875d12a6535c1f69bcd07ba67dc19a83d1312a52ac94c89592132134c26a8921219257dc77b97ad1ddd535eb3a895502a6554c72795d91f8637ac66f9b5918ce410c6578cbf173a2b2c900920317be2d447ba999f1bda655463d93632fda254ca6b895502a6554c72795d91f8637ac132935b3115535e4ac892116ca3dfcc0398c126d63b5cab68f1d29ae2b2c9009675173a480c5a88f75333e2f7cbf68caf26c62d947bf980731823b5c8218cbf1bda655466f956d1e3a31ecaa99b5918ce4daca35953f19865e8cb3e967f066a549aa6bcd2d2e36535c86297a4b60f66ccd34c9532c2625544a882652e82054c9ad988ab00f6f5cc035b4daaa6253c3ae8e053796647292dc94f12a657d4aa995d124b6232c49588a911461d847739b4d2c355dd65ee9807b00e5e4aa02c9550de21b548cb5b4d8c2a6d32acad55312a666cc06082472b2a1f2c3e683351242232cdac94050cce5dd4d349b0736ce476aa02c15304ca5bc412380c1077a5014b5a934b350a0a2cd1a95b92cd25e147c994f32f415656a039595280966ce4a999b30b26554c495894f311e25648958955048e57b441b99710f8a5ad4ad891552d522034a1295beb11f623ccd9895122464ac419884cf2aa60ef4d679b0136094ac6df09b1d12a96c06ad69357ad725762cd9d55333f266ca76dc8cb18f63b6c9ab9b01256260bacd9ccbf336634b456592012cea2e749018ae1129e5004792999f12a6554c9cd8b5127e66014b098caf3396410c7b6895116ca6c24bfd936302a63e0c68e920d2b3265548ba8cdf1d1e488c76b956d28d654fc661894f28022b84aa99675173a2b2cdac8e4f1c8a319c23795d92fb247dcad4517589060a84aa983bd065a45d4da183df325e5914041838b2aa2105c21199fb2fad3db6b3a89532c26410caa98959339632bc4a78acb28022b845ce8b5127e63db465f920124063c94ccf939b12a220ecdac8e4f1c8a4d8c0a997ff16ca6c2463395d936d63474c60920f28665e7481f8ed7244a379cb3a9043195e32fc4a98b9d2aa62b2c1969b432b5a47dc91e93bf17be2ec4661905931465fca6f3ccdf1bce55b45ef946b30fe631abf9d7f328d56c06da995612e556016cd98d2d300a6c044a789532aa62544465875d2fa2254427081cb02a64d6c80b57d1afca5b94d828331315e0f44b5c929b099e3f7a9adc75d10762544aa9935b2dca62547275b01b00a253caa9895136021d74c3496e51c9e2554de99894b00b0d144a99553129e2544465875d11566014b5c95d92fa25f9426783bd2b59))))) (q (q (q (ReplayFast.packedGroup 6 0x13c774830d36e6422a88fc9512cea4994c59947f173a2b2c5a88eab12a60cc4267999921aa554c46583f7378640ec8d1904b1f7e2ec4b7a8d2d20f634742018401223e337c8218cbf195e48047ba9813333e6ae49b18b651efe6f5cdb5920d303a2f74c03959932aa488c91498c11dae55b4b58998d1ef637fc8758d4326be54fc6618edba77e5a9c41d8eda9f7f554c39796750802100cc0e911f129e62cc0ab84670662133c3338fbf0952542ca4d92f7070e3d44b9787d1330d40ee93289512cea43547558331099e62cca3f99992ad23c6c81d967521aa3aac201895124ca100488f84492aa669dc78d967502ae6e6c19884cf28ee1d740d694ab36065d1c03e941ea077405cbc584df08926cceb3a815728ee6ccc81d926ca1ab254426791bf30d2254ab95d72b21aa40ee1e39a50aea3232caa94eab9d56254caa99751316e253c4a8929110324994b3a875d11960cc481d90c1099e6f0c8df971b0802100c22a95551dea65bcb3396f32606608c41687d70fa63d84a9088ad0daa614cca99422aaab59d4224845508061004aa9815708ce62dc4a783312f1640ec94888192aaa54b4a02991d2de25e1c7939269227e420c1dc94bb1df257dc044961b29ae5d22c8ed55311961d744a792911032599c9819823323a20b47b0861526893aae932895104ca59d4ba889532aa662dc7559b910172420cc66575192a24994b3a895527165d4405e80b92106253c3ae94c531994c0e3ae88391e2d499693289512606254aba5d465367e5b72981d675129e5ab40b595532bda20ec3ae88cb066269f486093030802100c2249bc32e365d2c84a86f51fca5154ab2855f325a412c97b8ff2a607253c41d97ff216a554c465875d2bda5ab4981892123a25d2cb928fdb0dea414c406996925ee40d2932c95312a24994aa998692cea0fdc4a7883b1196571cc379016a4cb25444a99869099e46faae3d7ff2e965c9437b95c6b0d359d42339b9b129e61a4198926521166342c1ad0f7306948169028f41a1763d02a6bc12d1d1959d64a9967512b2554ca6b99710cd6584ca1d87691ff20af4adf54d7acea25644a9943b0ed2554ca6b945f0fa21f3c9f054d792a225540a9955328761da4a6b88cb2be5535ea6b895533f250ec4a996752c2643347e78129048e2544b5d804f04ca2564aa98921060a393c79d846f373a3c6c6f8904b066a21548aa59f9aaa667e44a7955312a657b4a1d94d7057a25544a896bb048e232c183830506020c0c72796e52a4e6b7cc9695d910260cd487b86f51f860e0c79d842323416b7e4a7895112a659d4b09943b2aa6393c41d8e452dca549cb96846f2bb25ffc19a8fc31be252acadc812d21326b7aa6bc95512a259d44a996132aa650ec3b49a272d76535c7b65675aaa62544b3a8159360959d6b3a895528766d34afa82bd37c157d6afa955328761da4b3a895512a2133cda69611106a6f841988e4f37963814aa782c905865764a6d9a092a0e56b2afac94f2cea2554da6943b0ed2554c40c95f537c665b2b3ad5532cea50ec3b49a26aceb50ec3b4967512a2054cb089557313a6d34cb681cb099e0aecc82939b06625eb40d894aaaaaf5924b3a939b0396133c4a99553369a24acb08943b0ed22544ccd88cb106a1ccc13296bb02a65d042af9be1322a622c05e85012aae0cc4cb68e4f37ca67f4aa487c307a25764c498ef3324e413cd579464a737253cb779b4dac22254c4a79b4d12aa5ab44a8939b24b6443ada6db4d2c2259d486681cb0662133ca1d87692aa6091cb2496e105820aec7e794f70252637c71e88cb2be55b86b3a8247369a072c26796112aa625440a999f92dc24e6ca6b4e3dab965b84a7f8df11c7a0b74171846b348d637e134850131bd37c60c58df105be0b94ae45b4dac222544ba09b4d34d1637ec6f96b72b395846aa989532c224e3441b85931256253caf6943b0ed2393c97a88b32e0258444a895531c9e6f94cfc96b92bb239141989503099e6c74b5d95acae032554de58e052e0265fca6d87f12669540eb088837129e50ec3b49502ac23254419884cf2aa65844d3993d1360a5ae47ef5a73ac22254419884cf12aa69cc0a98fdfaaa6393c72295d91fbd5846a1d87692aa6253c40c961137963814daf57ada5365eb47e7529b899e01f4d81929b05ba5262a1dd43b12a6554cd8399cb12a267e4b5d543ba8766d74d8398c324b7554c4a8925b02b26c1292dc94f12a6496cb56909712a2013cb5a8ddb1bbe49b409594ff04ae09440ec92d121ee431c24384751d265d14d36509795964804b3a8b9d2406425cccf925b17ba5fb4d2a955312a6253c5b296ad16a23dfcc0395bb176247c4b5398d3240e56646ed8ddf12a249b409584cf18f66f9c465875d06626c14ba294832f4e62bcb5c8caf29a6471cb8394ff0066095c0ec97c330d668d41de9be0b6bb6c1ca1d98c32a0e6d74b6255f592a6554c4a795f52ab96d76aa98953129e496c4a8804f1bb6377cb56926d0256133c465875d359e0cc47029b052e8a6f84de598af2d720ef4b788e8d36ba66447de812f10ae519c3329aacad8b50ecd8398c3221f2b2c9009675173a480c84b999f24b62f74bf69a552aa6254c4a78b652d5a2d447bf98072b762544a83804f176247c4b5398d3240e5664b858ddb1bbe49b40959b052f065d14a4196b918ce) (ReplayFast.packedGroup 6 0x554c86a99cb12a562dec5b95532cea254c85a895104ca013ccb390d5289622dc4ac88cb0eba474445686351fb64232a25d55321aa25644a98921216a59d493598b712a2013c132944b37365aeccb3904b111e5ee48d18ef307d63fac3bf878329fa20028d1c8cb234542d686a8953216a253c4a990d5316e2544b09967537365aec12392990a1a402c7e1967508ce20ec4a7955321aa256415f875d1c8a5b94a9399d51042204c19a9a0b2d8e696414790992c2e515cd75855d113a576a94cc9512d7659d4dcd8fc3048e119c4a78953316e20ecbff90d52c26554c4ac8921057e43ec3ae8e4525324734b5d955321aa25644909675316e0afc8ba9b432ea1473681996e52a4e67544108813066a682cba88ef32d8e696414782a13172105c8e690992cde585ac5bd55321aa25644a9894f316e517c3e887cf23c643544ac8953316e199caa989212b8a457c8cc9615129e59d49358cdf208632bc5d88acb16ca42ec4a8947f173a4c4c68e8f412e6a48140b58cbf16a26e6cb5d846726c6512c7bf96f534b252acd819b6b1a5a5c6c7829b5301124844caa9223354e612c5e3909503d254cac5bd8b72b8a2544b3a95c312a6554c86a895911961d748e888b7115a18d47ed883b100162deae289512cea570c66f8d1d316e32bc65f8acb16ca481485d8f412e6a2f7cbf692112086655491189532aa64354cf48b9d17622d449b1944b1efe5bd4c038d2d31823b5cab68edb1f0962de4a990d52c255716aa990d512b2254c49089512cea253cae28667316e3ee4a2f961521321f443e791e337365aecd2c828d34a24424b2b55c5929e3474aa990d512b2254c490895117be20ecbff96132b8a0ef4c65895121aa254c85a83bd065a59d428682c72aa643544ac892102d66e6cb5d84672b5a68dcba19198b1976d0c85a9750ab8b2b2c5b2920521763d04b9a97ed242231ec4a789532aa64354cf495c531965c2c65798c11dae48945d8907b12b2337c819956d18ce47b4657894f280257145708b6512a231ec86a8acb16a25aec9b1987f2a564efcb529a83249e482493050b5aaa62564490894f11961d748e890b534923f6c8469159259a184c345901eaea359d4dcd96bb2ea23bcc7809724a2bf25643dc915eb54f554c66f904321aa256463d8cbf129e630476b956d354e54fc66197a326d6319c465875d255a4174b9d51ed9076232c3ae9527285a1f3ccb4508d92b2248484691ed28ad50564ac92912829512e86696752b1a512aa7ec08d29f94d7e68e935e9f0b330ca9f9aa7b002347483d9aa6a1ab59d44a790d50a12254c7c289512cea055cdcd97e50662133c86a850912aa51fccd784f109fa2734aa98457089a232c78192011da6410425197c31d1a5eea820c3eb009e554cb3a815708ce254c19884cf20826664bfe9b331e36579c7f58ee9061a04acb8393f0a40343544a896750a122554a3f97e51e06554c5ee8acb24022e749018b511eea667cbf699af1762254c8218caf20f6141c66f8cbf18f637b4caa979334ba5bd4c65930f266255b478e998d12a259d4dcd97e50662133c8969a9f34b1663669692291db6330ca9f9801331a40446ff90eb1a8634749af5793afca410c65f8caf15962d447ba92012cea4354284895512a251fc5ce920317ba667c6f6995518f6554cbf699af17624c4c4a9907b0a0e337c4e69ad11a5a5bd4bc998cb261e4cc4ab68f1d24523b6c661953f300266348088dff21d6350c68e935e9d1b00ccd6b4edb9db6554a781d553119659d40ab8467373666bc4a98331099e253c28489550a0e273437b96e529563c0c0d6812b203e3a3486094ed35a15f96b3a90d50a0e6bb286ad0d50396253c4a996ad2fca0cc44a890d5135a0744b3a9b9b08ce055cdfe908300666b5cd8181dd03b249c2dfed7e5208632fc65790d534ba072c5ee8acb240225544a8947f173a480c5a88f752e6a5fb4903959932aa59d40e781d137fa34b4ab495531f425d440ab846737360cc45d88953135a41ec68e90fb08ba6304238847b26625cac91296f52d4e48a49df8cc320b25ac48dd90452cea119cdcd996f077a56b4d1a81d92115411666f953f26be350c87590451ef661a46ff51bb929e61a441d91bb30de571abf2d0d50396254c4a796ad21aa072c4aa89532aa662dcb3a89ad378e25440e896b52fca6474a029082b23b59d40ab846712a6073c0e88fa103965ad422e9405323a3d62bf2d0d512a6072cbf2894eb23b0a2cbe15405929e2554a02991caf6b2554bda8f613005647677b96f13239435686a89512aa64994b3a8eab0802100cc8b96329d5743544a889531d5649948df95531d5643544a89265322e4e2a8dfd5530ed259d416382cb058a133c8df82bf3752645c26791bf29be554cde1967512aa4cac0b58265367e56bc465824b23160cc4267894f32d2414c83293ff1dfe52aa8c5d6751e36462ca089baaa717133c19884c509be5f54b3a8955271605ac05e974f2b5e092cba5845d08e25a0cd45574b8662133cb3a845f21225a0e74983dd078e5a0cd28974aa1ab3aac19884cf12a259d493298b328fe66640ab9b9b21aa100c81d84471f424a6c03e8ddf33ae5ec281dd67521aa1124755895324ca254419884cf2cea62cca3f999921aa554c23388cb07ee6f0c81d91a320963efc80b84df2f163facab4911f07d6)) (q (ReplayFast.packedGroup 6 0x517449095530076111422b850d02c2255c042958d079e37e4a5e9afd20664fa2d7ec4452aa6255cbb09085044a1f3c3e88efb24c66bf49634df9849237e46fb94c1210a03828b8d55312ae3bcc14c91711cb6395c1e782fcaca72484aa9945d0256058412489572ca6072471484432aea00bc7f64e299c5204cc4a84e299242554ca2e8f8f02560214124986f12ae594c0e48e2903f642640b094811c5e5fd44fc94a5087e21943008e331242255c23c89509c674d3c9a58ef732ed5296a5289509c53554c09581610492255c7148e331c6e3f840ca802f2aea50f2b29c9212aa651747c7812b02c20924ae58e291c6638dc7f0803b032950f6a5289509fc3110c2208fe09c5f2484aa9945d1f1e04ac0b0824930de38bcae59553025605841248957287a594c71384430882064cb11802f275150f6aa981c9025605841248957287a0584aa98249088611049a7916f309e4d2aa1ed43d032255d49a58e351e414ea614f934a9c5f38bc7148e37088611048b752779c6607ead21c4f9348539e619683c10a1a4b2c16b82d51cf22542d95c255365551764fc945d23cb255437b99cd23c95176490955312a2517412a892312ae61bc04283c1065a49dc05683e331f64ea4b3f9909225a04ac3ae981f2d726cac85c5277a8ba27e44aa89510dee418c49189212aa6255c489986f24ee44cad95c46f007649c2c0fd55312a209544ab99d129024eaa93bc03b12aa49dc8f2825524f2064c8e3812b0252119c7e1942b0eba18e431b981f365616e497a8fdb2e7150ae01a83c1010a0954dc694dd365e4afc1d5942b2dfd44ce4909553010a0f0419689f912aa1bdc8f297f52c164402a2ec9f934f54e4616b816f27215df6bbe945d22655ab60569624b65f00d4d97525f84aa00ec233926328b2497c8e357f58eba5fd4b5689212aa65c9c1e288df304e23944ab891d122625449ed90ef04924bd488596bb2e8200ec0a9958330aa0ff424f97231c0e5ebc41d855f2b5a416ca2a95051f5617bc9f658558a166152877c9212aa65c9c4a893db2fea0f1446f98270dee43bc12a803b1d8201e4b1c97329d835ab449089572aa65c9c46f98272fea12bc1ff93bb2d724bd41e288e5123a244ca048e07259620ec831905b0abe3b04a2a50ef92a227e4d3d97271242554cbc38957324e00ec12a93db0dee5fd41e288df1246609c4fc986f20c643bc93b8f452c726544b1298292de26504a4a4f459242255caa9992700760954b9393db0dee5fd41e288df304e3d14a0480792e653d16b5689212aa65c9c9ed863713f21bdc93b92f512ae649c01d97f511be609c472891d12263d142d7979b0b6a16ac8ef8833332a5bfc2e78efd1e2a157cc8f9752ae4709246e4957733cf01e4cf3528792c657dc23591c6ae67647ccf3cf1537053d16490955300765c9cbfa83c520f95fd649095532e4e0f1446f8923304e23944ab89f930de02dc97680b1016a255437b97f530be254496b82590076649cb5c92f91e8a502477e829f33ce6cb414795ab292a5f14b99926d01124a1ab56d7271242255cddf8950ae4f239441d8800ada35ae4b685989aaa63e3ca279931096e662283fd8fb33a13e1e17a8f870256516483f8204a5770f047bb5281810a096c26a8200a1fb06fc87e4ff7aaa662dc49587330f8e19942c88ff725024aeacc8c95133226efcb3a599192a2253ccc898b72e4e254a7f1d8b70f8a554c48f8fe30b2202243f4838d06c56646cc8895506720ef4b3a82c7129e254cb5696f12e4566464aa98b7129e254c37b98d4ae476ac426798432cea119cdcd9553316e5c7478d97233322548c730908b32356ac6c5b9553356255e4b3a850912aa62dc4a79af32cea55e42838509224262dc41a9553129e5fa4b7d94faaaf362dcaa9957912a262dc41a96752aa6253cb4a9531311662cc87b994512a6164c2ae892b29f24f943098615203e55eca6d95171de154c60e598b72cea54c4dc8895304ca4de2a64d553129e4ad4a64569592aa2544c5b96950f8e6fc2b4ad69512a26fc44aa5695b16e1f0c4aa91212aa6253cb7d8f612d296fc689098b72cea554cccd951f377e6fc2db6c37134d94486890967536da255428498b72aa6253c4a890fb32be62ccb42988b0802100c87b8f6f12a657b441b915b260a61048b0892b0b264a8444f88c31136133c2e89b2735ba5de499983310bba4e5c147954f33e60d9ace2d8b7129e20dcce25b6da24259d4db6850936c6254adb6d8b72cea25440ab9121057e119cdb6847d129e254c9bc97e7009e3cec78d971cb6c76d8c4a75121b16e55e4aa956c3b76e5b0cc4b5b89b2aa6e227c7cf8f12a15e9ebd391212f4562ae01d98aaa6bf47f49af989aa4a743dc112821b0b9e16b49295a4db49a16dc7f9503f85960f3cdb28fa100f6038408096792cbd61ee3d7987aa42f337c90b9bb7207e4cc491191faa4bf3e84894536192b2133c0e5989eaf2f32fc82197969e9f00ec126958d079e05ac04298b91e9e4d8407085e128aa157c92f8eef2cf24d2cd44983523cd3d3ec5c908520f943f60dc8ef2b32f665c7775a9b848e0584d4d90fc9f9362dcb3a955337526a1c7e48f4eabdb554caf6894f22c262dc2c9883729f224acb3a97a92bfe176c7b890f70dea515474c9a0d1d3a204c97b91ab2666469cc229054a2c31b9c8b058b7b16e) (q (ReplayFast.packedGroup 6 0x666c9c18f4cad1f142c9358dd11b9e5a3a935cfa72cea072c163850b0672133c1de97712ae203141db8375316d3e9ebaf98b712a6164caa9891f0a1659d40b581cb129e0ce426783bd1f4e5d7c935967508fa254caa998b7123e05ac4a797ff0e6669f480c98092e3a63548ce99c49f4f6ea439988432ffe6a1c3e287e934fa0e34b318fa71fc6432c7788efb209a55947f29838a4d720dcc5b575faebe49acb3a575f92a2142c06082652b3e0594b1c975eab3b03142838247305600ccace819b213939de73b8e5f1cd24c54ab3597392b2682ccb95a13b4262562918c9590fa219c48ac4dedb33e37b2d09da0b342548b64ac866734161ee48ac4f5f88ce498acf0cf8f356143868708510a4ef096412491969c5b38b493b4fdda406667c7ee99e11ebd6006c00922d24624d7c8085a0bb4165204490955328ba47e44fc9a0b252e3ab4d4e9afd116e42e4320862d010a25440a982491246255cc3780b7078262e4147886330ba57cc3b48ee710763be401d93e90516558ca6585e1323157cec3789231242255ca2e8951353a22dc8fc9afd2aa602dcc2e832d010a5fd4d05959b0782582c1c389f9252e62e41479a97123a57cc97a93ab371a554c01a802f349e3bcadc6db8d2cc220ec40694550b621e149e694e5264d52063ae883b1001693eaa98f8f0492513cd278e432695682ed4e9afd116e42e43169ab2b0bb1d749d5985ca3f35fd4b095a9d9242554c3ae97f5353a426446e961323f220ec9d99a97100147e6490955328ba61bc49189510eba47e4d059a9d21322374bb094810256255c77994bf299a11bcc0c5481aaa63e3c0e381c9010a054c1248957290245c4a2193ab24da3bccb2c8133326200bc9d49172a8873e3c042824903f60e2ca218e0b2d9600bc9d980e0b53b2484aa9945d23f22544d0589f92fea6bf4c3796132b360f3caa98153353a68fc3ae935102a60f3cd4e80851c3a0e2c93c934308de65f4b5d8fc29c3b092470e8363051e390c0ef934b29023bdc85c885f1d6265da9a8d553010a255c85c93ab32fa4d44cdc828f10be3ac47ed8ef705164d2a9a8d55312ae49b4779812b026659649a79350b47f11bcd95803b238e077ccde597d82a609248b8997d03be68fad05c9212aa627e4bfa961328b547e649089f92fea554cb09945b2fea2484a2e89512c26054caa9824923f202bc0599761066a0f3cd05846f36565d3409494bf1dde0a2ccdc5a0b9242554ca2e8f8f173a2d44a1b920335fa248cc378951197e5fd498e999f12ae47e4b678bdf2fda481c9b18b6501562b84c4c98072b32584c1e7976111ba0cd405b8cdf016602bc8218caf1a3a09246979a0b1e0250341c599b917620a3c8f896871d725a9cae58f2f31a6382cc4b837d2d966e24bb392c2b41724844ab892328ba254465f97f535fa554c7c78b9d16a250dc901931d333e47e4b678bdf2fda481c9b18b6501562b84c4c98072b3202dcb72883b2c260f3cbb088dd19be02148218caf1a3a054c1248d2f24da4d0c5d891f12d763bccb3e803522e265f4096828f1d9a682ca1c98dd070a0e2473796a731a6625cdc490b130ee4c542c38edd209e460c2af85ad0ba5516e1e7828d34a2516cd4e51f9a8ba2544b5d89212aa651747c78b9d16a250dc9019afd124661bc4fc8951197e5fd498e999f23f24d8c5b289572c266454570989937ae6dac906883b010a410c6578d1d02a6092469796e930de27e4491892112ae554cbfa945d35fa2544c8a883b1f1e02143ae92f502a6092448e891308de22ccd95803b297e04b4bbd838b079e4fa407093971c2a042c7048e0f2c9e51549409099252e134c2ae9a9d0f9e1f44943933d23a639c4b0c56e9a1725ba41e798191e0250341c58bb123e2612cacc951322026734196960aaa272f7ca018fd32d4e39cc736826131a6544cc4b92370716021419683a93372582c70c828f2d0e572a91bccdf2dca6e2491b9252add342e4a5f83cf00765ba2c0cc9212aa65fd4b098923197e5174d7e8951079e255c7c78b9d16a250dc901931d333e47e49b18b6515c26264deb9b6b241a20ec0429043195e34740a982491a5e3bccb3e803526ca2ec407091f10bc23b74a2a90f729d61744b968c7b30321a24c3b99551792612cc608ed7244a493482c97a3277e4dacb538c6725a62f7ab74cf8f010a054c12491c701c206cc70a810b1c1e4a0484c84d322025ba2c8ac15304926454237974d00760f3cdb294beb22b099486699150eba054c12490b927566eb48808639209243647ed9a4b2c0a665cdb256539ba21bdcb915171806a06c4b2c58b9878250e2856d0ad1de1589ea0793652696589c7795afd9242554c01d892112ae554ca2e816135fa62e48b896531cf220ecdc6808504920f04ab185e12c06563416394550ba2157c78a91272995594e490955322e21d74c5c965328ba0924bfa89572c260214a16917120664fa2a16c03b27d20f3c070942d079e00ec81f9a911f3950b641d942d1fe620042dc95dea2e362e4a2e89212aa6255cac69084b1735174490895731722542ccbc035005e3f0cccb4ead9f1e071c7565afda8ba2484aa989572b1a6bf484298b912a16bf64909553079e5174c37965308ae113422284530a1a00ecd7e91710eba09244ab99a736ca20ec8198ff3285a20042dc95df8f9e577c7a78950b5fb) (ReplayFast.packedGroup 6 0x55c23c803b36ca6742b82d70512ad6c66d8c82c708ce00ecc21953b25b5465ed5b8f190dee465c2d59b2f29ba2564283968f350e50fcc379a2b2d6a524cc1f9802b457256426780850a0e0954ab8944f016268aa8cbd521232e3a5ca965755ac4a69d4b12895912a66a1c4ab88372eaa4fbc3999691068a133cd405755aeaa6a1c88c8953106e3c642c986f712ae24ac97988cb2182598c2ae952d1d5e46cabaad62512b25d54d435b1984aa055cd8c8467078a00ecb0e99e524da5a7c7795625ac4a20dc4a99a0f099e6a1cad199e1010a0ce41e0835f051e199c37b97212d1e418c75f9a0b35ea600c7599a7b1d6a1f143ae9029101a597440e98670dda1bbc86f92351eaa3d4ca3488f71cea62faad1c75d2b455896b1289533416199c75a86f72e423abc41b92b7373e683cb479bbf3006255c44f9848ac4b119c1639a87078a00ec17a9b1912a6199c12a8157015a589493694cf032a04acd07977d2d1e4182a67c25502ae533c095948ca99f6c64a675a87b16e66444ac87c52aa6254c41b8733350e5a44a0a83bd065a0e34adc92f31c8d6646b479990aa8723fcd0595429d8f25647639a129f43254c0e481c7010a05ac12483cf1f4268d49a590852ee645e4a0780310abe20ec07085e128a965a63ae88cb32d16fae0b580851f426fac145908534d548861249221349a42b2c1bd5f7306d6cae45b9b2a9bef4c9cd954df39be637dc07054d1a1ee1bdcd4453bda77a34bcc005afd9f126682dd4d36312a15beeb058e551dd563360e589592d6a63348ac4e6b89a6080473583629f9339547bb4fe391ee2562c66da0b12a54cd64219334ac1f1f144ac581d92b2199cd0999c32c153926267833106c5642e05799bca62f092498b59f59e9662dac1bd081306d638e6e48dd131c566f6cde850933ea642c4a889531c921004201981c9c931d74284955311965a3cc5b8e49129e1ccc41a960f10120f4426798cd34fa0cc47f18fc8b21766f4cfa990b12a167d6cde9a7d33ea072cb7d883b337a14244ab9ba912a205ac4a99afd29a23a8c754855d1ffe42ca751d9bd12a65bec4ab9afd1d46232cb9250b3a1663a9ccf754d1a1ee1bdca684ea990763aa2751c9530ab620eca2a8ea31076255c3ae8fbaae07072c41d85092e06156c4a8816b12a66e7cca294d0ae07255c48f87330f8a20ec4a985932cc65a44b81905f099e021419883cf06c567d6b7d968f218662dab7dc95133c2133c0e599bd02d65a3c41d85090eba5bec042824933ea580c28480b3066255c2b01d603264a68944a98335079e4d848508f7712ae61bcc2b9364adf75a3c3ae883b0a12554cc5b833110025bec9b094db30b6254acded9bd2fe35a3c3ae9a24b37b66f4b3a8f8f2fe211bc45b803b079e6d3c8ec80b3210a3e24d9651d9ac920f3c7c78249354202140e59891099e03847078e3f0662587ca538f7723b253dc7358e631caa14048e38963038a3bcabf8c9512cea3e3c04284cf2fe25d8419a961f369e4212bf8d675079e3e3c1249aa1010a072cc4884cf195e66f45ef8b9d2d1e1d7463d91cb2fe2140427a83311c22587ca538f771a3a59f4a148e6b26ca39547e28fd525fa3bcc87b8ae1006e254c5d8900d1fe60384b968c67102616b441d880110420444c3b92272eb22d9498a9287197e53bc7ee8f0b344e660482193132fda34bc31688ab3566485c4679810a6cb0d8c9b29535282566f6cde968f35d966f6cd49675099e25443ae833122162294237803b02a666f48e359a9acea3e3c1249aa12d1e25443ae816d0c7218dcbc388cb12ae1384a228fdb316266a4114982100865efac10c331010a133cd815115a9b64454c105787acea0214267833111565764d8155438cce23d2b47d68f2a8600ecbc383c5068a4f6caf89979039602dcbaf850b12a2054c4a9959f2ca6099c130978b068a4e4c931992708de393c4ab578ba50e5e2c3dc88ff0cce5fd447a5543b2f24f6c318875d33014f6eb4793db12a15946b4793db12a157c6b478f8f0396092419c84cf07820214d5092bb06c654d472a8ef32be25a3cb28895132f25d7cb4783c11f1e092404280b73542072c267833906c654d495d8e551de64d942f0850b02a6254cb019543297e11bc41d875d2dfe393c85c9455115616344ab96190f0a62843e79596aca34f6c4a855f1806e558acbcd68f1f1e072c12480b732f257c419c84cf078262440429aa12ca24aec70a999cabe325441a2968f12a6092405b81cb2be2099c130816b0a160b1cbb5959ca1231574a965b878b0e6e1abb5d76b27b6635c848978b31525f52848d09135161174c8b956eab3b142cb4780b731ae254c12481cb2be2099c130816b27b65d7c1e2976b00765674b29928721065f52cbcc2c72d1e3e3c1249aa1010a0f04267895102d6072ccbc968f03965d7c05b850b12a2254c9ed8339274a212498083f712ae6f0cb8d98092eed65e688c9b190076119c14599792ac637e4d7753018a165a3c05b8339274a212404283c1099e072c98094e10ea6568c1b58362adfb5bf44a9568f92a25a3c93583510186373c6e48fa72cea05ac0e582c7316e554c28591c92cea05ac4a7850b03963e9c93580c3316e554cbaf930107ee254c421892b1fca5c6caa68e8b2729472626783bd23923eb4787977132763e44a3292831cee3834146847121fa)))) (q (q (ReplayFast.packedGroup 6 0x2562d05da0b12b1516ea2d8958a42f430c90b524ba186492ac78d0c331e1656e861995aaecb430cbb254b7a18652dade3d0c3378d38967128958a7774eec4ac5ad1a1866b42837d06f12b16deedbd8958b6976d2c4ac587da18661f276fcedf12b1470e86191c29dd73bac4ac589fa186627ad59dab312b154bea978958b497692c4ac55abab562562ce6d9cd12b16236861988cb14f430cc5355b3a18656caba1d74312b158d6b1a8958a52b430c94a560bac162562adfd5bf12b156c6ad88958aae3430cab854a9a9522562a37d46f12b1437686e8958a38b430c8e24ff59fea25627ffcfff12b13f6e3e789589e973d2c4ac51e58fa22562c0fc8e112b159563358958a0c719b44ac55358f7225629edc8fb12b1453e861914eafc70a3cbf15543acea054c98b50c3a186550cbf88954aa87430c3dc954312a5430e8619675010a133c19893db2a6a3f243ae895120c6375c6ed812b365642e4b2a96b9303d418e861967534ea133c042947504aa0cc49ed95351f9269eeb0f803b297163d6a2798f4aa6b430c1e79674a7b7430cb3a83cf34ea430cb3a8085099e0cc41b193db10761d7412a94752a6a12ac0e5895312aa69ec9dd86f720c6479431b863912a25ae47ed838d347e2034a1589530dee199cd0585930f8a3ad4b9093351d5d50aeb2a85b912ae5374a1599891c9154d6d3a90c32cea133c19880851f920954a2783632a6a3ddc9ed9b6934ea430cb3a8085099e0cc4b0f8fc904aa513c1b195351de600d4ce9812d28ea3ddc14793db0eba4bd441d968f25f22554cab80e125de25446fa8de91bde11bc0bc885f11563b94471960d119e2034bcd90309bdf69d48619675010a133c1988fc904aa513c1b195351de600d4a3a961f25f20384b478def12a65ae49dd5b69aa4e238c4a89b691f0211bca5f91e512a54f6e47395272d1e25543338952b6d359d488588b712aa09247c05851b0a25ae4bc34e4992aa430cb3a808512a64eec7e186371c923f6c9d954b9a9726da2d3ec02f2f8543fe1e290fea187430c4a99a7d0cce4f6c4a79553316e6644c3195bf0f8a20dcd5b88070b4a53629edc95133c202149ed84cf12a669f437b8667236a49dc1e78331343a4394cd787d10f9e62accae92d723c6513ca059364b1576e6cc5559afb0c251129edc8ff0f72254cd3e8667341623d2d3eda7d10764f6ad3ec95112aa072cd3e98b7335e133c0b599a11d5a5772cd0da7d316e0cc4cd053db8f7225549ed895334162004ad888ff11e969f64aa9a7d12aa4f6c86197030eba67d27e4cfc906c5430e86199e11da64334b1c9b4f3295430ec5b999121853b4e86684011da543368668955279249744a9866712a2055cb1c9773079e6cb47779a7b1ebd4976c5b999121854f263dc90cd12aa550c4a950cda19a66f2c9dc0b132755d5ea279364af37204cbcd5a759f1e6ac2d96c34b36596a1e77b92b2a00f401c4ac5861b0c22554d43816133be5a3c4ac89530a1a02dcba19a7512ae5d5c9e483350f7242647d08950b4eb61844aa9a872d1e2564d3a83350ffa1ee44aa816133be071c0e4925d0a1a02dc9d283e107824b2cc6b80852d1e25644a99a0b2e864dfc87b919912a20d8c7f398f9071255d4840938eb4eb61844aa9a8702c25a3c4ac89533416143405b974322b16186c308950a32f03842f0917eb0c361848cb9a7512ae2564283968f065a6a1ccf09b4f099e254c96a9285287e02d497c95711dfa5ad43ae980312a63d843dd93cd0fb6416aa1fda8733c20cb48cb89590a0e69d44ab9861369e254c96a928507824b2c37b83b7109263e4777943f099e02141b5828b06d163e61e0928d31f26c5a942c3c112b202c4c8f928506e60eda96ac0850a0e0ecc96a925d37863be441d92910dee4b942ae8ef12a5a4612c30d9e1350e02148cb8959078239241c3832d099e68744a99b4f2576141c37b986102563bcc9c8943f06d60dbcd8c83b332764972d8cda8712b26784da78507274a0a2c97c5861b3c2254c4ac84cf350e6d3c1e0850704aa618492e92cb36326a1ccf08255099e02140fd99d3078239241c2838924f2467c0ab84df32ba064cc1b803504123f0ad8cd43f251a63e42af883b28a94e4605a9390a32f254cd438255010a0f048cb9b1933c26a1cbaa80850782465c01a962536ae392493c832d257639542679a1d051e6d3cb47866734166a4c12a81570dee69ecc64819308d24e9c920832d2eaa6a1cdab92bb051e0f04b47866734f602147249279099e687472a98c908d2465c01a825502ae064c9d3812d299e418c77f92a110be23ec4718587110e1bdc3339a0b0eba46dc952902910e621ac4388ebf317a41a2920c95707ee1384920930b2676225c80f942ab63302b4c7d5197aeaa6784d43808507826d5c72484cf352609547e18de1289d6d5edab9a872eaa0f041968467368602143339a0b23326074d0e9279319309540ab908b31916d5ed4380850cce682cd3d80b722b21f3c3e891e336ad5d563dc9542b5276a1cd4982d712a64a3441d855f28aa0f04c7cc0b5005e095404298f929b95896b1289592d1e254cd4399e104aa5d5419a87af0f8e1ff43e180850782465cb12895933c25d543d784cf350e0f043e187c7066a5a3c4a9825502ae02b4d499b1912b20f0404292bb099e0d8c72a970507820954056808531f6) (q (ReplayFast.packedGroup 6 0x4efcc42922528f25024c7c5479995e2f746ff8b9d313247c4b5393bf18f6319cb3a8cdf28f24454ab68acd1e7e5a92d5bd675106e6adc9498f68a0ef2544b3a8dff369e374c9e58255010a0f3c01d9077099e59d404283cf06620d8cc48989f347e255a83bc95520ee42147e9919721ee648487b8dff04aa00ec04283cf1ba66d3c84291972d120d04c8f8f152dfd6486cde833132425bfac48d6751bfe021412a8dd3369e00ec1e784cf06623f24a5c8e111de625449368e6b31224f2cb3e8ef312a249b46ff9675099e674c12a98910076575c0888e3f2a1e11b48e396b30ed24bbaa87db1312a2011cb3a803b250e543c0c382292d660af48eb567dacfa59d401d846d2216471ab3ed67d2d1e4be427f93e901c2044471f92871c62254ab3ed3cb12a237fcb3a84cf04aa0cc47088085079e3f2477995d91ba66d3c01d94b915c259f47bb828f33a604b49b18cdf0eba410cbc38863114a442cd1d943733521b0cb9151d7a3ae43842875b1392a2121c7399af6a7974f2c4a85a39851a68e4d8953cb82a625540aa81512d7259d46ff90dd099e3e246f099d302f205ec6ff967504aa02144aa90dd099e513c1e78fc91ba600eca5c836330a24f2c66f8dff2cea0954042895521ba133c1e78fc91c223e1cd828d2e9f0f25546ff90dd208659d45708255010a133ca278ef32cfa4d8c1e7803b286e575c7c3933f10765ca43c59a52a86f59d4633922717ba37fc5ce8b51286e480c7b5999f2fda50cc4aa90dd195e31ec8498cbf16ca6554c4c995b37ae5dd29e5c085079e0ec41da93cb297968fe86e8953347e4374b3a8dd330a207448748950b47f6144b3a90dd137e5ad40e58951300618c4d1f9aceb0a30cc4267989f12ae59d412a808534ea513c4a888cb0eba6142868d2912c595da6bb488b50f761edcdd69b0f1de1491e04284cf06720f047e456a5997e330cb5292472f2e4342c0eda0b3039437686e922d12a543764a990dd08ce501cc5b825500766a544ab958d010a0f3cd058fd932e63b1cce1923123326074a2d8fdb343a3d848699a0b280e62dc7ec945b079e0214c0e919933863b1cd4a895721ba563477b98ab12a1434e8698efb12a2055c93c98ab032a3724d43812b37d562aed0e846704aa00ec0428157315649e4a6081951dde04acd3d96530dee4b5a86ed407316e1d741e7910b12a2437473d8e7f1dee18e4ad08df708de04ac094967934a2254cd058fd923326874a5f93baa1bb4374237906f12a5437686e8fdb200e6a544ab8951280e62dc1e790dd23ca3f6c7b0833534a2442c01d825524e204aca97895100760954938812b12a6682c9dd9199352e52faa97d6e512a60214d0593bb2a5e4664b6785b933b54376cb98952b52b1d74d4a986121ba1d74a0398b7079e6bb4a2283352252501cc5b875d322e232cc57986135da511419a96e504aa00ec22d895128b26e6ca55923d12a544a68949bd312a144a6c8b803b11961d74c57825528b2471c8949a1d247a254ad4ada95379669bccb98952a1bb1d7486e88b5375a6c3cd378eb4a0df682c85c997324623f6c7b050dd9076618486e875d201a41bcce69407316e39844ab93e92d9e56ac4a95407ac1e501c4a95293a67e16b48c1517f80f202c48bf5093a1264a4c7a48f4b079e0214843909325263d247a5875d106a583c40685ad356e254a843db2f356e254a7a5c75d079e3d2c6ec8dd71baa02b404290869e934a4c8498dd91bae69d47a483c533023e74b779942b30366048498f49078a5a3c4a99293006e37646eb8dd5106a1d744a88f19356e06c42af855d267e459c854932112ae649c95986372d72427cbae85ad257e6cbc96e92ed03ba07cc1da83af229d4acea9092b30b563bf497c92dcb3033d243ae863130c266027a4c9532526424c3ae8f4932da0cc4d3a8085099e0f446ec8dd7369e69ecd5b85ad365d4a4e12a9093aaa659d44a8991737355bbeb7790931e9158f6b1e88cb0eba4a4cd3a8e611146133c04283cf1ba60cc46ef9a1d33320744967563d92a2254c3ae88cb11464a4cc3098b732da6e6c198963d099e548c84594aaa59f4b3c92f599984aa0214a2799991de66e6c4a85991b32262dac3dc81b078a61eaca1c03b04aa374c04283cf369e650a86ece7f1d063a1486e5991b322253c40c976caebb09540d8975cad476644058991eae4737440579722aeaf5d5c1af4ddf9bbe5a8ab6ec4cf2db955de0578dd12aed374e6e68dd335f9373e6e798e312a96a861248f8f3541589e7c796269f0f37fc7c35653815e594aaa1d54312a943fe87f894ea5db4bb470357f1afe22552856d6af2159434ed0590d2a58b4b144a756fb810a5bec4ac5b2fb65e253aab1c2492ac54326d0590c89d270cd4749593bb276664298bd31712a94aee95d9990a187430c9b05801b002430cb185961a1866582c58d0c3316155667c79558af4f5e9c9df52eda5da6642b28d65112a95f8ea5e97e305f1402642f8eb91ea53a4e14787d52b715756d05915d2caa6accacd59df92aa677c05b82491fa638ecaea84fb1ce602141e08f8f1f860e141c495931d2600dc4a892872bb211aca5e82fd20120a3c1a9895703fa11cc9d38437267148a69149765243e47f48084f2996ca67845ce8f289f1f3e3cd584dff9f1e6ac28fed1fd218637fa75ac959218665cc4a9542b8f72) (ReplayFast.packedGroup 6 0x69f2bf0d4ff116a5ae44525279a7660ce44a899e12576133cb3a83c1010a0d8c12a9b4f29fe5a3cc2892792d6a07444a997e11fe259d4da78dcd1c86629cbc189569fe35f0c97c90e9005e53747f882ef03194ece9d990dd12a94eceb3a803b276653fc8319287217204b40949675116a1d4c81696d11d0a479c04281df2c3d4ecea7f96750ea64ecca7f8f8f35ca59d494390b9116a1d4c81696d120c63a148f28f6112a2550c12a8bb11fa63e3c5ce9ba929fe38945a88b6515c262648f8960f208632fc6578f29263a667cd729675250e42e445a8753205a5b448318e8523ca3d845ef97ed240e601cacc9955025a04a48f3812b12a2583468e8255010a02dc66f92232c160f3cb3a560bac1649e47e19b2f2cea02dc80694feb65f6cbc8c18de91f8243dc1129bb718f65464a7585ce9fa73f4c1308267079e53fc71289510ea65b4445a967504aa02149438e6b2c1649e41c2979f03194ece9d99aa92ec259d2d54daa920f9582eb058e932d0d6edeb3a8085195e6edc76b956d277a5e5cbd396a7178e07acb0f51e792a21d4cb689ae5116a59d412a808526963bbc8428ef923ce3d8478a95431fa6254c87b9a0b1fc6426476695f921923af4d3f93592c1242548c04fe3b41659d49d99159232e3ffcd3f9358a133254cd05826704c243dc78a8f8f04aa021484c8fe327b65ec4c0f95e122261aa410b983f26b2172c8cb8ed5107a66d49dc4e85825204ac09689512c1a3e3c12a80851d0a3a0c73f8efd0e2651bc7ed93a326963bbc84293a71d9221a484c97b123ce255c78a954527665bec070926d1de637a477f8edd22ee5bf487b8f1b1fe9418ea7f9ae5116a3e3c85c967504aa418c9a59635264e59d485c906326960954b1a94ff0ea65b44d7288b5051e217c32082ef1ec54c9e9938e851d0639fc38990c9274665dc75c86410d8a6194b558f52a0c73bf4145932792a653fc4a887532da259d412a9287264e064c93c83cf2b714c9ed058753264e38948319158a17359d4a7f90b921ba25540598e9507a26d2a85cc95112a653fcb3a88b5217267840428ef7250e406c7428e830e266074a7f901b0e263a0c74288b52cea42e46e68dc921d200bc77b8255250e49e4c069675010a09541e080b51b9a37248749a0b33c200bc07090991dd63f6c75a91592d6a513c17099deb01b603432093a2b03b0f04b05981d2746190494592332011406ed0594ff116a59d480d89571cca58343a588cf21724bd46e68dc921d200bc04280b504aa0f0407094dd1dee4a1c7ff9159348246648ae8363343a5bec7f193db24f20e348368ef10c5a0bbc0c64ef19de23a9483f96ff348a1e6c412918ca50f53fcb3a8335250e63344a990632caa5a5c9d9959b1dee4b141969b7aab370cd44a998cd2d6a59d4acd9a4b2cf16336c668952b697207c96258cd866a682c8ac5287a50e0cd4b3a80b3319a59e4d25959b12a54a1e86e8954a9ff53fc19a832d0eba20ec4005355b26e4d5494354ffacea00ec04283cf04aa53fc0709b4b2d6a4d8c4a99a0b21ba25548cc81c72c3e4212a7fdb4b2d6a4d8c4a99a0b2cea53fc9e58085079e43743ae91591f724664d2089551fb64794b7d94a91d5a587c84293271c2e4d2c4a8965f2c7652fada5d36312a6682c6ff967529fe4f2c12a8085079e00ec7359b4b1b92372c6e695d52bba502497c982b347237a4c9b93551de638547078e172b96596c84c91991d2604b4d0996872e865f8cc9c895508de658c733818cabbb59d41e78dff010a4d8caea8dcd1b963bdc12a8e6b279653fc01d90dd0eba43244aa95dd21325bec8428e11326e4d547798fd312a237d47398edf10765764bcf88012172471c7ed90f8b697254c9b1967504aa02141e7803b3696558c4a99b4b1ba253fc9b193cb2cea0f3c86e8955015e55dcd448f1521ee039cd28933f2dfd558e07080af2ac55756b3a8255007603840599563a1ba2552da5d6751bfe09541e780851cd64f2c9b19a0b29fe6d2cd09915d12aa418cab195d520a23f4c77384fb1ce638ec9e5967529fe09541e7803b368664dcbcf95e51dfa3bbc4a895f729813b9eb3a95d534164574b2a90631dce684c4aa959b010a0f3c8648fdb34a23e7499f92211d2e20eca2a5221a4422562ab1da1312aa59d412a803b01c2538cab180ab2dca20ec86485ad2e2d5796af2928712a15756d098955079e02ac41d90c90aba5154d28933eb3730cd4cdc579f88d65e7aa7fc95312a24d8c09593cb2cea09540d694ff116e57548858955116e42e4c66862d35655756b1a95d4a6c74f2cb3a8dff04aa0214267895126c604ac0d69aa1289e53fcb5a9ab512a54d8e4a8936316ca59d46ff9b4f279609540428b9d18ce489c1e7803b195e41dcb5a81cb03a237844aa8bdd12a62ec4a5c92391f9e4ca40268d1d15c26b4c9c38cdf36de49fcd5a8fdd0c6e2d44d2e90cf1e726264dba9bdf2b3247c4b5399c72b52534cc4292232ada6adcbcb94b726e26002a5cc3311bfe41dc5d881cb17ba59d45b29b4f1ba6133c12a8085173a0f3c01d8c67195e3f2468e934129722b84db794ef1fba4c4c8dc8c6718f62d9457094ef1bfe2e745d89b6f1fba3ce4b4c8f2903962f746f6895312aa1bdcb3a8de11dee0744b5a895126c66d3c9e58caf356a600c3ae883b16a26974867863731324dac8f894d32d4e))) (q (ReplayFast.packedGroup 6 0x5f164a999170b2620dc78b9aed0662547cde392b51256133c39987e9071a529c04480852f8a3fdcb5792f3374256e2de3c9572a3e254c78b86f72f060fdc2679bc6aa3f3c5cbc189513736547c1988ef31e2e5e0c233951f35da133c4a883cf343649b2779c94f1de66bb4a8f8ddb2db93bce77996bb2d1e3c5cbc1846734ea6bb44a88157322e547c4a984cf28f6641ca9195212d6a5cbc1988e10a807500cd365bc7b78e6ed4d685917b5da3c5cbc1991703965ad4267833112a62544d5a9ad6b22f3c5cbc19aed099e0cc4c3e84e112ae2544c8b9ad6aa3f6bb4267951f316e0cc414692e6aa3f6bb4a8f8085099e0cc41e78fc89fef6bb426789531e2e554c1988ff7256a5804a64551fad1e3c5caa99aed2a3e1f0cb1e5aedad1e6bb278bc9551e2e1424d5f98b7129e5a3cbf8807d2a966db2bf8c9552fe23c5cc58850934ea133c0e589512c92091cd4d82672d2562c6d5f89551e2e62dcbf882bf12a211f428484cf03960cc4c58837706ea6564ab85b6db6da62c2d5fd7f11e2e25444aa816b0a12133c0e59abf1b9e0cc4ab84f17ad1e53fc3ae883b1e2d5fc6bf88955337a0d0403e84cf0396642cc3e98b733220dc4a5357f1afe253fac85c95112aa072c284990aa8070dc4c3e5577aaee3bbac85d90b280549b693698c8b5af055cc5b808500766b5cdcd9b02ad1f5a3c4aa98612f0759d401d90dd04aa254ca7f9aed0dee0cc41e29783016258e4cf396a2af074374a7f9aed2f06255c2709675221609544a8875d324e04ccca198ef1c2643a2c93d4ff35da43744a8978312ae649ca0484e12cea0f1419889530dee00ecd67875d1bfe3bcc14c8e5329fe20ec3ae97689ca7394c2379bad24e63bdc05a951b251a3c7c2af97192a124fb49d895931caa0be2939d27337255e0eb3a83c5221600ecd6789510eba37fca7f978311964a44d9598af2c5a3bccc2c8ef937a143a687483fd269d6b3ed6789572cea00dc4a8895321ba53fc2709357078a442c12a81b1300618dc31c96b91f123c7cdac971922fe3764939929503ba0ed4a135803ad1e5484b4794ff2cea600cb5a86650cc63764b8c85b524f53766c938255078a138401b8dd91bae45fca049bc5311a4714ad984ff076a509cc9b90ff03e6043cbcf9270a6af6bb4a7f5acf92a26b3c9ab9b04b78b0ff493990e93789650eb3a863104aa5ae4c774dffa1ba37fcb3a807f328600ec12a83c5068a416cb5a96ad2f820e9c4a991832d5a650cbe083a71bfe59d482d96b5068a1bdc33286632ba251d497c8efd1ec266542da9beea30757448c199a50926383abe0d67532865ab405a834520b65ad4be094ff2496255c46589530cca4342b56d675328601fc01d8255078a5ab482d94ff32ae465c41d971912a61edc8489454a0b759d4ca1968f00fe416cb3a8dff328602d46ea505bb2ae53fc3ae881920b6254c3db97b4aba35744ca1547584aa01fc0949475040a124c70c4dd59bb63754da784cf22760a2ccc78fa8b2876bb4a7f4fa99f525a8c77755d1a9fe5744ca1967504aa01fcc3d803b1bba376c37b859337066b24bac855d267e54b4a71985f0b2659d42d588372bc5650eb3a803b04aa650c1e296acb6572544b3a825531de04ac0ac9b2b11496d661649bc4b3fb42148bec085079e0382ca1c07f01fe4374d3a99432a9661eca7158ef825663bac83d90712a964de1dd993722f958f6b1e99fd1ec153fea7f9b59276652b4c7a9a752cea25542678255010a6d3ca7f895723860ff484293c50ea640329e2c3cf278952b6b3a94ad276663d412a94ff0ea60cc4db788b512a2054c455940b1196255c86182291dba4034b235b6fa76669d4b3a94ad36de0404ca15b6f97ba63d4d3a94ad1bb22d945ce94ff17622b84db78fdd2fda3ca4a77920712a61d4c45a9bad12a2695cb3a8caf361e4d4c45288ab324a2d44b5c8cbf3132347482198072b326554b0690cf23e26ee469751f1b1ea337c65f9043276669d4a568dd9173a2b84db78fdd2fda32bcd2b94ef3132601c8f896a731a65b0c998956d24461bdcb3a8dd726825584c7896b12f2e48a4bd197a71a7e35049b38f652a32225c95e8accac1b2f749d998f534ea2e74a569a5716ca2b84a7794ff0ea64d4c5a89899300e22d4dd69b0f324a410cb3a8255114a347401a895103625ae40c68cbf115658346ec8bb136de3f74bf68f29240e254c26780852f6261444658e6d1a5e3bfcd7b9b131c72475a77fc6f72cea4eccc7a8255010a52b401a95611dfe53fc3a98caf18f6403441d83cf242e460cdc393f4a95b53fc9d998f5066269d4267967504aa0214a5694ff27660cc44a89a752cea07442678255010a00ec1e78dd336063ddc8748e2d02560bbc0ca54ada89e3f0ca5696e49f135ae43188192a78b072c26793c51f125d5ac7ad4ff0ea64eccb3a8dd312a663d49d996512cea0f044a899e1010a0954da792f929ba5a3cbf092790672133c1b192470dee38c401d9b8301c23c5470b993b24da3bbc0c9812b1f860ec4de254dd899e0ce4a6e97c32ead63d6a7f978327665f84b289675248e255cc7a86310782254412a80ad010a63ec70999d100766d92c7ad3b32cea2544cf0924707820954056808531f60ce493c84cf06c663d425184ad2fc24aecc98967507820954056803b36c964c69368ef3326204ac83981931c82) (q (ReplayFast.packedGroup 4 0x7f441d8385340a3bec8be94d12396465caac8de91bea174422591771e2a386cabb5559b16e02149a5955902d66bb41e7824922fa6a24b138df31c7e099c8199b369df762dca15883b21ba69441e7808523ca09244a990851df669bcb57855d100a4a4ca2a4ef7b16e4374a9a94ff02d63e3c0428fdb066a09244a99a0b1dee02cc7ff91991f42513c1659ad89f4362dc4a98ef7341654d486e8fdb1ffe4664a7f83351f41583ea9a94ff21ba583c28198eb025604a4c5b953529fe690c0b58085066a09241e79a51373600ecb2f99b928c60a2c9aa99fcb1d762dca9a98eb29fd583ec5b953529fe63ac86e953529fe05acb079aed066a62dc094812b010a53fc1e79b9b35ae3f0c0ef99fb28c150aec30942b29fd4376d768954b46b62dc04283cf233268d2d28d8b7079e0cd4a9a9a50b16f62dc4a95aedb5da4372a15daed2855682ed769a0aac276bb4b095a6fb5da69ba7ffdaed1ffd3f6ed768fdaac1f6bb4b0751e5b5da4792b2adaed2ca954d6d769534b16f6bb4c5b960f2aa63ec4b3a91592b626184adf5aedb5da0cc4c8b84cf1e2e5e0ca8f81d100fa500aa8fd9171e2e547c4a99bc7256a5f14a6d8ef735da0cc4267978321066584d3699172f8a1f1ca8f8f170f864b244a98f5d2a4169b6d36836d06e261f40e7928f2f85) (ReplayFast.packedGroup 3 0xc30960f2a4d61864a998612c2653fab07c9512c1e54d4a7f91e51fb650acc5b958d32d2255aa15d42b2a6a53fc7c796b51fb6583c8f28127258265a44ab58b7b16e3f6c4a98f8f1ffe4374a9a94ff02d65ad42ae883b1dee42127c7d8b728563bdc86e95351f1e021419a824912a6682cd1a934b2332513a842d0851dde5344972542bb16e50acd7690dd2a6a53fc0b58e6b2d6a4c5cd2883cf010a3f6c4a996551ffe583c8f2824910761d7c2ae880528aa4a4c01e90f9215939aea9a833512a6682cd1a9199316e4374a15953529fe05acd768ef726964c5c12483351f1e02141e78e6b34a2254ca538e113606)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008240800800000004000840000000000001000a020000060200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008240800800000004000840000000000001000a020000060200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008240800800000004000840000000000001000a020000060200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 54, 77, 85, 87, 100, 154, 159, 174, 207, 219, 226, 229, 235, 250] 0x40008240800800000004000840000000000001000a020000060200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
