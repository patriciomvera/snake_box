import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc8589310)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1322240c809)) (.fork (leaf 0x1822844e899) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xfedf63ea)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1aa2d44e895) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xe3dc024e)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1de3ac578ab)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x114e2226a)) (leaf 0x1ae31c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x19e2444788b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x124898)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xee19c2b847)) (.fork (leaf 0x1722a452889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x10a60d264)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1488e0))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf0dda256)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xb8569236)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x12363f272)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 22 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 28 6 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 18 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d632c5586b)) (.fork (leaf 0x19623445883) (leaf 0x13866927e))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x122894)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x14227c1081f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x103e003fe)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1722644a889) (leaf 0x14685c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xe95cb252)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63cc758e3)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x11b62f26e)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023c4748d1)) (.fork (leaf 0x1a228448889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x12681c)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da3345688d)) (.fork (leaf 0x1d62ec578ab) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x1348b8)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x5b036)) (.fork (leaf 0x1be2fc4f897) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xf8dea25a)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xc157b2f4)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x13c848)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f63bc7586b)) (.fork (leaf 0x15224444809) (leaf 0x13f84e))) (.fork (.fork (leaf 0xda17426845) (leaf 0x121812)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x13e25c0f817)) (.fork (leaf 0x15629c51883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xea19422825) (leaf 0x101dfc260)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe65c5388)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1622bc5388f) (leaf 0x2bd))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x11762744c)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1de3ac678af)) (.fork (leaf 0x19e27c4780f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xdbdb024a)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xd219c32863)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x10ce12422)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2844f88f) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xf4de2258)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0xbd5732e4)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x126e46274)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13a2344580d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x123896)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2bc53827) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x107607262)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1762744d893) (leaf 0x14785e))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xed5d3254)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0xb4561234)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x11f637270)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f63dc798d3)) (.fork (leaf 0x16a2644a893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xe0dba24c)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622b45282d) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x111e1c268)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x640a813024043084)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe619431843) (leaf 0xfbdf03de)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc4d82302)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x13d8ca)) (leaf 0x1e23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 1 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 27 7 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14624c41803) (leaf 0x13466127c))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0xca58d240)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1c22844e891) (leaf 0x14c868))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xffdf83ee)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ae27c4c897) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x128820)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b5))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13683c)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1de3ac738af)) (.fork (leaf 0x15e27c4788b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xd95ab248)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xee1cc2b853)) (.fork (leaf 0x1d22e454889) (leaf 0x151872))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x133836)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x14227c4d897) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12c828)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xba56d236)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x125643274)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(inc h 7 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xd1d9c336)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xde19c17827)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x105e04262)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13e2744d893) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xeb5cf252)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xb255d2b8)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x1388c0)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee3d479873)) (.fork (leaf 0x1a625c49883) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdfdb824c)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ba3544e895)) (.fork (leaf 0x1d62ec5588b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x110e1a268)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x73066)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xce19431823) (leaf 0xfadee25c)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0xc357f23c)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x12ce52278)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 9 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 0 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 27 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(inc h 35 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d638c5586b)) (.fork (leaf 0x1922a444809) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xce595242)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xbe16c0f81b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x102dfe3fa)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1422644b889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe7dc8250)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3cc6a8d3)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x13783e)) (leaf 0x1c23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1fe3bc678af)) (.fork (leaf 0x14224446889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb215422815) (leaf 0xdcdb224a)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023f44087d)) (.fork (leaf 0x1d62ec568ab) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x10de14426)) (leaf 0x1b235469855)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x7)) (.fork (leaf 0x17e27c4d897) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12d8aa)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0xbf57723a)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x128e4a276)) (leaf 0x1ee3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 23 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 26 6 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 34 4 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xae15429813) (leaf 0xd5da4246)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622a453889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x10960b264)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17627c4d81b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xeedd63aa)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xb6565234)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x12163b272)) (leaf 0x1fe37c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1448d8))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xe2dbe24e)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1da2b45282d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x113e2026a)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x12620c09803)) (.fork (leaf 0x1c22844f89d) (leaf 0x160eba296))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12f82e)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0xc6d8623e)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x104a07) (leaf 0x130e5a27a)) (leaf 0x1f23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 36 6 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f63b4758ab)) (.fork (leaf 0x14622c41803) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x120890)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x19222424809)) (.fork (leaf 0x1422744c821) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xea19431825) (leaf 0xff5f73ec)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e638c69873)) (.fork (leaf 0x13e2644b893) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe45c124e)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x11562326a)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x19e27c4888f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xd85a9248)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xb215c2a853)) (.fork (leaf 0x1722c454889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x10ae0e264)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf1ddc256)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xb956b236)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x13a8c4)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 14 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x15626c45883) (leaf 0x140850))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xd159b244)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x1318b2)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b22e44c889) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xea5cd252)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0xb155b2b4)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x11c63126e)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2023c4688b1)) (.fork (leaf 0x340580a012223846010) (leaf 0x144681286))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdf5b724c)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x110619268)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x6d05a)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x12e82c)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x11e88c)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x12be50278)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 0 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 27 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(filled h 44 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 35 3 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1de3ac5586b)) (.fork (leaf 0x15226444809) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xcd593242)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xba16c0e81b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1025fd3f8)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e27c4b817) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe75c7250)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1de2fc588af) (leaf 0x63e))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x11862926c)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1de39c678af)) (.fork (leaf 0x16224447889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xdc5b124a)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023c440871)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x10d613424)) (leaf 0x1ba3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x159eac556))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xf5de4258)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x11d80a)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x13b8c6)) (leaf 0x1e63ac71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(finish h)⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x15a2744888d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xae15429843) (leaf 0xd4da2246)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x132834)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17627c4d893) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xee5d5254)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb5563234)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x139842)) (leaf 0x1c237c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f63dc79873)) (.fork (leaf 0x16a2744a893) (leaf 0x146685508))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x12781e)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1da2b45288d) (leaf 0x15687c))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x1358ba)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4e891) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xfcdf225c)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x11f88e)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1f61ec2d83b) (leaf 0x12fe5827a)) (leaf 0x1f23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 61 [45, 29, 125] (by decide)),(inc h 36 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1de3ac7186b)) (.fork (leaf 0x18628c41803) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xcb58f240)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x13a2540e815)) (.fork (leaf 0x14e29451883) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x130830)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16e27c4b893) (leaf 0x1458da))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe5dc4250)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1be35c678c7)) (.fork (leaf 0x1622bc558a7) (leaf 0x2b9))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x116e2626c)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19e2bc4788b) (leaf 0x142854))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12589a)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1b235c2c857)) (.fork (leaf 0x1762bc568ab) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x10c611266)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17e2844f897) (leaf 0x149862))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf3de0258)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0xbc5712e0)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x125e44274)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 7 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 15 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15a2744688b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd2d9e33a)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x620bc1682b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x106605262)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17627c4e89b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12a8a4)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0xb355f2bc)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11e635270)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f63d479873)) (.fork (leaf 0x1a62cc49883) (leaf 0x145683504))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe05b924c)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1622b45582d) (leaf 0x1558fa))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x11161b268)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x610a212422843084)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xd619431843) (leaf 0xfb5ef3dc)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc3d802fe)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0x12de54278)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 0 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 27 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(inc h 35 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f63ac6586b)) (.fork (leaf 0x13623445883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xcf597242)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xf616c1d81b)) (.fork (leaf 0x16a2b452825) (leaf 0x14d86a))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1035ff3fc)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b22644b889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x129822)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1de3ac738e3)) (leaf 0x17e2bc5582f)) (.fork (.fork (leaf 0x108a0f) (leaf 0x11a62d26e)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x2023c4768e9)) (.fork (leaf 0x1a224446889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xdd5b324a)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x10e615428)) (leaf 0x1aa34c62855)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x5602c)) (.fork (leaf 0x17e27c4d88f) (leaf 0x14a864))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xf7de825a)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x18e15c23843) (leaf 0xc05792f0)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x129e4c276)) (leaf 0x1ee39c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 26 7 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 99] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(inc h 34 6 (by decide))⟩,(up h 115 [123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15a2744680d) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd65a5348)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xea1942a845)) (.fork (leaf 0x1d22a453889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x109e0c264)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12b8a6)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x11b806)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x12263d272)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f63cc71873)) (.fork (leaf 0x1aa2744c895) (leaf 0x148689288))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xe35bf24e)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1da2b44682d) (leaf 0x15787e))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x11462126a)) (leaf 0x1ae34c63857)))) (.fork (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x18620c21803)) (.fork (leaf 0x1822844f891) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xfe5f525e)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xc758730c)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13e84c)) (leaf 0x1d239c54869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 28 5 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da3ac7186b)) (.fork (leaf 0x12622c41803) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x120810)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x15222414809)) (.fork (leaf 0x1c22844e899) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xd219431845) (leaf 0xff5f725e)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f63cc59873)) (.fork (leaf 0x16a2744a815) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe3dc037e)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x114e22442)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e23bc678af)) (.fork (leaf 0x15e27c4888f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xd7da8248)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d22a452889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x10a60d418)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023e4748b9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf15db256)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xb8d6a236)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x13a844)) (leaf 0x2023846f8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 14 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 28 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15623c45883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xd0d9a244)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xda19416825)) (.fork (leaf 0x16e2bc548a7) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x131832)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3545a875)) (.fork (leaf 0x1722844c889) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe9dcc252)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xb0d5a2b2)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x11be3026e)) (leaf 0x1f23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2023c4748b1)) (.fork (leaf 0x1a22c448889) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdedb624c)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1d62bc5588b) (leaf 0x154878))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10fe18268)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x6a054)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xf95eb25a)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x11e80c)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x13c8c8)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 27 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1de3ac6586b)) (.fork (leaf 0x19224444809) (leaf 0x13666527e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x121892)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xee15c1b817)) (.fork (leaf 0x16629c51883) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1025fd260)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe6dc6250)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1a233c668cb)) (.fork (leaf 0x1de2c4578a7) (leaf 0x2bf))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x117e2826c)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14224447889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xdbdb035e)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xda1ac32863)) (.fork (leaf 0x15e2b45582b) (leaf 0x152874))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x10d613266)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1be2844f88f) (leaf 0x159eac292))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xf55e3258)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xbdd742e6)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x13b846)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19a2b44688b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xd45a1246)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ce2bc53827) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10760740c)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1762744d88b) (leaf 0x1478de))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xeddd4254)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0xb4d62234)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x11fe38270)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1aa2644a893) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xe0dba372)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1da2c45682d) (leaf 0x185703604))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x111e1c436)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14227c4e899) (leaf 0x14b866))) (.fork (.fork (leaf 0xe619431823) (leaf 0xfc5f13e0)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0x11f80e)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x12f65727a)) (leaf 0x1e23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 24 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 27 7 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(inc h 36 3 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1da3ac5586b)) (.fork (leaf 0x18624c41803) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x10114b) (leaf 0xcad8e240)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xde13c1780f)) (.fork (leaf 0x14227448821) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x1005f93f0)) (leaf 0x1be33c658c7)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1288a0)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ba354668c5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2b7))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x1368bc)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19e27c4788b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xd9dac248)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1b23542c855)) (.fork (leaf 0x15e2b4558a3) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1338b6)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x14227c4b88f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x12c8a8)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x107145) (leaf 0xbbd702de)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x125643484)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(inc h 7 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [101, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 3 (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13a2444688b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd259d338)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xee19c1b827)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x105e04406)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13e2744d88b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12a824)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0xb2d5e2ba)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x11de34270)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1a626c49883) (leaf 0x145683286))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdfdb836e)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622b4558a5) (leaf 0x15587a))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x110e1a432)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x2102202402803004)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xfb5ef25c)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xc357f2fc)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x12d653278)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 0 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 27 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 35 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f63ac658ab)) (.fork (leaf 0x11e23445883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xced96242)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1035ff260)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722644b889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xe7dc838e)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3cc6b8d3)) (leaf 0x15e2ac5382f)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x1378be)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1de33c5786f)) (.fork (leaf 0x16224446889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xdcdb2362)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d62b45588b) (leaf 0x153876))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x10e615266)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x87)) (.fork (leaf 0x1be27c4d897) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xf75e725a)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xbfd782ee)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1021e43a839) (leaf 0x12964b276)) (leaf 0x1d239c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 23 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 26 7 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 60 [58, 64, 28] (by decide)),(inc h 34 5 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1da3ac6686d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x141852))) (.fork (.fork (leaf 0xb615429843) (leaf 0xd5da4346)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x20230440841)) (.fork (leaf 0x1722a453889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10960b414)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1422744d895) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12b826)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xb6d66234)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x121e3c272)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16a2744c895) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xe2dbe37a)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1622bc568ab)) (.fork (leaf 0x1da2f45682d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x113e2043e)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x14620c11803)) (.fork (leaf 0x14227c4e821) (leaf 0x160eba572))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12f8ae)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xc758723e)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0x1021f43a83d) (leaf 0x13165b27a)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 28 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 62 [64, 58, 30] (by decide)),(inc h 36 7 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f63b47586b)) (.fork (leaf 0x18622c41803) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc9d8c240)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822844e891) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xffdf825e)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e634c59873)) (.fork (leaf 0x16e27c4c897) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe45c1380)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b3))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x115623444)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1de3ac738cf)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xd8daa248)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xbe16c2b853)) (.fork (leaf 0x1d22c454889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x10ae0e41a)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xf25dd256)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb9d6c236)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x124e42274)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 7 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 14 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1962ac45883) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd1d9c244)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x105603262)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xeadce252)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb1d5c2b6)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x138840)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1a625449883) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdf5b736c)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x17a2d44e895)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x110619430)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x72064)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xce19431843) (leaf 0x12e8ac)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0xc2d7e23c)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x12c651278)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 9 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 0 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 27 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(inc h 35 4 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d638c6586b)) (.fork (leaf 0x19226444809) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xcdd94242)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x102dfe260)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13225c4a889) (leaf 0x14c691520))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe75c738c)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1de3ac678cb)) (leaf 0x17e2bc558a7)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x118e2a26c)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1de39c6786f)) (.fork (leaf 0x1a224447889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xdc5b1360)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x2023e440879)) (.fork (leaf 0x1762b45588b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x10de14266)) (leaf 0x1b2354698c5)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x85)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x12d82a)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x11d88a)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x128649276)) (leaf 0x1de3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 26 6 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(inc h 34 3 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19a2744888d) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xd55a3246)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xf61cc1d833)) (.fork (leaf 0x15229c52889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x108e0a264)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17627c4d88b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xee5d53a8)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xb5d64234)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x1398c2)) (leaf 0x1c237c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1aa2744a893) (leaf 0x144858))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xe25bd24e)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1de39c578a7)) (.fork (leaf 0x15a2944682d) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x11361f26a)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x11620c05803)) (.fork (leaf 0x1822844f89d) (leaf 0x1606b9296))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xfcdf23e2)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc658523e)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x102a03) (leaf 0x13065927a)) (leaf 0x1f23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 28 3 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 36 5 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f63bc758ab)) (.fork (leaf 0x13224444809) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xcbd9031e)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xbe15c0f817)) (.fork (leaf 0x15629451883) (leaf 0x1646c1580))) (.fork (.fork (leaf 0xda19422825) (leaf 0x1308b0)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe65c5250)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1de39c678c7)) (.fork (leaf 0x17e2c4578a7) (leaf 0x2bb))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x11762726c)) (leaf 0x1c23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fe3bc758af)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xdb5af24a)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x20238440861)) (.fork (leaf 0x15e2b45588b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x10ce12266)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1be2844f897) (leaf 0x1498e2))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xf45e1258)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0xbcd722e2)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x126645274)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 7 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19a2744688b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x123816)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x106e06262)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13e2744d81b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xecdd2254)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0x11a804)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x11ee36270)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x145e84286))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xe05b9370)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1be35c4f897)) (.fork (leaf 0x15a2ac5282d) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x11161b434)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2402803004003004)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xd619431823) (leaf 0xfbdf025c)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc4581300)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x13d84a)) (leaf 0x1e23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 27 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f63ac5586b)) (.fork (leaf 0x15623445883) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x122814)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1422741081d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x103e00260)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1422644a889) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1298a2)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc738e3)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x11ae2e26e)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023c4768d1)) (.fork (leaf 0x16228448889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xdd5b3364)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762bc5588b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x134838)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x5702e)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xf85e925a)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xc0d7a2f2)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x12a64d276)) (leaf 0x1ee39c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 34 7 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x19a2744680d) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb615429813) (leaf 0x124818)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xbe15c27847)) (.fork (leaf 0x1622a452889) (leaf 0x150870))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x109e0c416)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x148860))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xf05d9256)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xb7d68236)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x122e3e272)) (leaf 0x1fe37c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x148689510))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xe35bf37c)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x17e2ec578ab)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x114621440)) (leaf 0x1be35c63857)))) (.fork (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x12222408809)) (.fork (leaf 0x1c22844f891) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xfedf625e)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc7d8830e)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x132e5e27c)) (leaf 0x1f63bc768eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 14 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 28 5 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 22 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(inc h 37 3 (by decide))⟩,(up h 117 [118, 119, 125] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x169a285c7230e4a23d2284c4bf12e212f2283c8dd0b0225ec2bf4319862e24f418c45058e2a264c389450391ba15fc38082230931125624a88e28a030ce44a0833a89ff20e42a888510d8a209a27ec8dd0cc2156446e843b107216020f8c1f103d60aba270c8df014e0e24085438b87120e2c2d244df91c222dc31344db85c217a428c851489b3029c19944d18bd2227444544cd91be14ac2d244a585c214642aa851489470b8409e814911c214b428a44a1852e0a4c167410f821e237a24fc7230e4a181c307889b113223d4320849d8c7e126224dc717131e1c6a24cc7270e420b6224bc2e5075911ce3c38472892b08ac3b484738f160b62236c52b0f9e1452235c7470e960b22140c24d04960aba115c8e30eca0a043b44229845208ac16744699b0a36521ffc3ff1781119e1ff8bbe88c70ffc5de446187fe2eea22fc3ff17710d9e1b38ad488bb0d9c569445b86ce2b4222cc367159d115e1b38acc815b02b45634455815a2b12229c0ad158510f60568ac0884f02b455f437f86fe2aa2212c37f154d108e1bf8aa488430dfc551441f86fe2a8220ec00b1531106e1ed8a4888330f6c523441787b6291220ac3db1485104e0aa8a26878b0f1450b4411878a28521ebc3d714110f761eb8a06870b27e41ee838513d5103e1ee89e680b7236402d404b91aa012a01dc8d900750b1e16388e4881b227424086108817091c15744098a4a16b2203c5b30a36161a202c4fd09fe23d2201c67711bd0ffe5da8001176d0fee555851d15590f6631a86370c7218ec16c83c38e7e1d0c47a410b8216237a1dcc7d10fa60b221cfca1f0906288202cc49500b223821bfca9d05c22a7a056cabb157a02ae055853111c202b2055c8df01550dee55589251559033656b8ad9019a036446e855311bd0d9e56483051595055e5458a89123e2982040c08114e9002e0058a8514ea0d8400583a507b62a140ab8a391492296400583db02aa2a140ab8a8714da29bc5308a55148e0fec51b4361923629320abca75145e2444518400b87fe055c1ed8a4b074a28f41ec8a2d078a28741bd836706fe0e7c1dc83610016364c6c889ac8017002c4dd436186c227221dcc3b913a50e7e1cf89e086ff0dfc4f8436786ce28021bdc3c3141d055e1ed83a502aa0f141eb8a5d14be29345248a39147628c45148a171412100c1c2837b13d227ac4f289d902ae275a201c9f909ae27d21ffc3db074a05545388a7314c20f8452c8a4914760fee5138a1f121a28821f0ca61122e29321eec3dd13aa0b6c4eb43dd86f627621edca3f060629021d2c15507b228aa0aac3db07ba0e941c2837b13f627f44fa89e913d627944ec815513ad0f761eb8a0a87b70f1450c43d987b20f5c1e18a0c87b30f1450d43d79406000c50243c594220b7c50943c386ce0e944ff436786fe0d9c4f7437f873e0dfc4ef439f87720e7c4e843b987720f0c6c88d8f13550f0e00589b887730d844e343a586ce0e144f6436786fe0d9c4ee437f873e0dfc4e7439f873e0e946c78d8d13510e9600589b6873f0d844e2438586ce0dec4ed436786fe0d9c4e6437f86fe0e146c68d8b134d0e1600589b486ff0d844e1437b86ce272c1bd837f1b12361c4d1437f801626c21bdc361137d0d9e1b3837b1b1636244d2437b801626ca1b3c9c106c323644de400b91aa26ba004c00912b6002a1a8c00912b2002a1a7c00912ae002a1a6c00912aa002a1a5c009129e002a003c0091276002a002c005120a001a182c0051206001a181c0051202001a001c00511fe001a000c00111fa000a170c00111f6000a16fc00111f2000a16dc00111ee000a16cc8db11ae23c2167c8d911aa23ba164c8d711b623b2157c8d511b223aa152c6bf000d0a7635d8006850b1ae400342818d6e001a13ec6b5000d09ee358800684bf1abc00342518d5a001a11fc687000508962a380068447151400342218a86001a10dc541000d084629f800683d314ec00341e78a72001a0f2c537000d078e288800283bb143c00141d9894a001a0e7c4a3000d07062508006836f127c00341b3893a001a0d8c49b000d06be24c8006835b125c00341ab88da000a0d4c4690005069e2338002834b118c00341a388c2001a0bfc45d000d05c622d800682df1164003416988ae001a0b0c453000d0576211800282b710840014159883e000a0abc41d0005055620d800282a7001c20c8004829f001c20b80048297001c20a80048213001c2098004820f001c2088004820b001c20780048207000c206800081fb000c205800081f7000c204800081df000c203800081d7000c2028000819f000c2018000818f0ffc00440b983d2001205bc1e7000902d60f28004816706bc00040b1835a0002057c1ab000102a60d4800081330694004408d81720012045c0b70009022605a8004810f02cc002408581620012041c0af000901e6046800080d70214000406981060002033c06900090196033800480c7018c002406180c2001202fc05f000901260248000808f011c0004045808a0012021c043000901060208004807f00fc0024025804a0002011c023000100860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e0028017000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x15fe2bf88dc88df161c46e44238b02237220bc35111a1100616f846e87af00242004023804600fc016436191c218dc2884071884601c45498a8909f62a2a038c7cb082e29d41b0841714ea1f2c03883d714ce293c20a875b073e10441ee877f081e278c48389e486c32984532836107ad01c60388a4c8cb331dc32c8c788fc7120444e851d0c0d03c607888dc840707f410182ae8fc30f4c053837a8fbb197c24084c28b772c342dd8b0e8f430bbc15743e580120f94200440991be16cc204479b8f361e8447a47db90921f66415899510451dfe3bf89f6882f105c53e45538aa635623ebc5531aad1f2e20b8a7e873f0e7c511475b8eb628ca2e4c1210b92237a3e2c83f1055067e4708057033e057a2d3c5a711bd1f0e31c860a845b30941168c268f730c0c23f87a5094d1e665af863d16c11e5e31b851b0c1d1e3663b878d18f11e4e2e3813705b21e3e00282ce8f0f2e6c0cc8b988f032db45b78b5f16c22d4c49c8b4a8e5330943948c268e871e7447a46278c4e238235ac8e5122a0ada035c1df067901a60358069021519ee4718233057a09b22b3c4990e860b62089c11311bd151644d889911e9137e42886ad104513263c4878511e912ee47381c5076e0c4a214c3d302bd0b3647282b9059a0ada20ec8e10926137a20cc39101820d8a209c5550ab60b220ccc1990cf623821f0c147028a0aba1edc8df0a5e1692156c2ad0f1a238a1d2c5670ad20b221bfc8e705d60db4189437b872e1ad21b3c2db08510a562b1855d0591055647085270c6e18aa056c54511c1020614a829111e5002e1bd878106ce02b41e28ab906fe1064209800b02aa0e941ed8a9915122a6c1f08081149a2a2c25d8a208103289c51d8081149a2a2c2648a308103292451b8a4714b629b40408a808827104c52a841d02ae29a220cc41d02ae10645368a8300162a6a3c0c0cd15c50dee57b8af50f022b941bd8ae68f030f1455a845508ba10960668ae0878b10943c0841715060f1420c8a6e8f032a5c20b8a7d14ea2a5454589211511105e1e28a6b14d20f841ebc38514a10f161c2841314ad0e1620b87810f0e0f141eb877f07091e1e1cf8a248f031d6c51a477f93e611444fa477b974e001c5d4477997c200145f1477597de1b245f8477199621f04659476d9a5620ec69645538aa6239a3b2cd7506a235da20dcd7d001235fa20cc41314b6106c3ad83a51471104e20c8765073e104a3b2c75b146d1d8e5ea81e117a5057e0af88e08ebf027c08c81128ebb237c08e8035021d1d6e517805914611d5e60f8c33186a30946138c1912863042016c43f11aa00b23aac2d906060b3a3a5c1d503fa06d23a2c5250b551d0e34a87068e8318e431b84988e6300040f987308e5b1cd447a472b8e261c74222871105b21cb447a47118e561c4239fc841106620a2398c1bd03691c6e415899710491c4639882d88e1b12ac21684288e171d3c23b846e8e1312a425582c88dfb133416446f188fa0b7c3a784850b351bbe44e86088ddb09ec12886da8dd307a40f286088dcb237c2d481e7034a0b6236dc8e30c9226643b546d58c8a190428546498ec6238a0f3c8df0b4a079c2d446458c8a192424c46d3846208bc16746bf91be19dc29485a48d7b014416746bb96be19345b046b998ee31e430187a311c51ade44489991121102e121840a82cb059447046b583be0cca2c1c58311b91ace27481af0d6313d416c42c7858a0b1c26246af814a057a356c6cf0da20b22355c8e705ce0c54350c345068e0b3a1b8c30105fe0aba1b4c36906e223ca0d7c4e9035e1392345c76511c51a261db82eb07591a1e3cf87a505b11a1604a83188b4b169446f468391ce0d1c04a83168d03074c1a285d3867a24a419b45cf8ba6173c47a45d18ba2175c47a4675810a0b3a2a9cd531aaa154c44f88e28cb31e5c3c982d88a7b19cc29e4657924e044229fc8470a7d19563e587c90591194e24c87008c7f2c4c594463189ee13e42d04623890e18b2310c96509dd187e24088e28c331db447146178d522154282461591c219dc24685f30a7514d645485348c27073c0e084bc8c23237c08a8929021d088e11188dc89af238446e8541044618ba265c4cb09ae131a1a6cd3f069a3502301cc77053231e2300c2d90d2a1db22fdc551105117de6248c5e8beb154442886c50b290d2e65f834b1981168e6af85a28bc718c447045038e021c8428785028a7b198425688cd0ab214f432d434f869e35a22d1c34f1acd09a613488e28a57152c29584da8b4322b445288f48b331684275459191ba16442cc85828b43258c276414991c205242d041c7838e239a2d0c6370c61167e46588ad0cea234a108c8dd0b0608442c0422184422372111c223043615fa2a0c54111b916763e0844f0a6d14ee29d88e08b3712a42374221844a08842bf426984d224f413545978b6a16b22cac8291342209a2c7c5b50b7223d22c6cd090692342a2a9cd53077a35522a4c6ff13261bf22a3c79511e90d3e6b1834f1ac9151633b853a8a871d4c1dc454183ca079c2bf453f90721b14298453d8bee17d4164453b916a14bc31345138ea6144a29cc8c911a514de272897109cd14d645888f48a6717cc2f882c88a63233c3e3882c8a43154441745138ea20b2208ac11511bd14464708631131218a2287c1cf04360b62286c5a512f6) (ReplayFast.packedGroup 6 0x178e471847f0c1607642c34129890e18e42f189790c59048e09181290941249609c808e8caf23840b1891302c9043e46f8657021d24861de888a8f430bb43d0491f837606d248dc1db0369245e04a80f68287050c0a082ae922b06fc0da491182320474250490f81421612486c2fd05f60aba483c119023a0b3a482c2f312070edc1d643bd877a239a480c4b5080123fe1028207055d23f66428c870c0631ac47dcc4d18ad23e61e980a5066523de6718cfe90cf338c67c446199a6329c230485798fa3242425c75518d921166298c6c907f314c633481398563102407c411182920266008c148ef7300460d47758ef61dd2402cb6516f1200e5b28b7e9003109c5a747fd96722d3a3fdcb3916a90fe61fc8b28819b033458247f795d62c123c9c0cd15fd1e1e5758afe8eff1de4687885719ed1de63b8885719f51dc63b88779109633523b8c77119c91de63b68461108a32a23b6c765107e324a3b2c763102631fa3b1c755101e31a23aac755101231523aac45f100a310a22fc43d0f0e30b221ec4110ef2305a208c755082210f422f8bca8eab1d8c60144118b3610444018b908b37154c4008b7a8aa7115c3fe8b6688af109c3fd8b50884f109c3fb8b3a884f0fe43bf8b2a87f308c422b8b14846303342138b00819b107c0668aec845f08c43978739045e1d521fbc5c102661e4a1cec75308ea0b7c2f5848f0b35072e1ce81ca80670e74019403d87f200f2017c3f7005d0e161c2886687bb0e1453c83dd0eda2a4220fc385083e1d9453d434d869a154a42fc85f0aa5218e1a6886291e3217c43148ef9a0e346a476cd051a3523ae6838d1891d3341468c48db99b633c246cccdb19dd235e64e846691a731d464548d198e6322a465cc75191123166398c889187312463048c19896317a45ecc21186d22ee6118c369173308c61c48ab88b630321ffcb8507fd22a65c383fe913f2d745b8487f96b62dc243dcb5d16e521ce5988b4490e32ccc5a3400b80162c82434c00b163d219e53c841e870b219c1c28a5290cf293c533441b9ada106a22ecd6b083511566b68d70884b35ac6b8407180e22c22207c071160d002e038800b16150f162078aee80e3219c212845d08aa01c41e28ab690cf103c5794865881e2bc220dcd6f08350d3e6b0834e8aa735442a948639a9e154a3ebcd4d0fad21866a587d6869b34a41a6485f9a4e0d323adcd250eb52176691875a8e5b348439648599a3e1cb242bcce10ee3212c6684467995e119a231ccad08c50d2e655834b0ee232e21a5c34b198d212e422884b194a1dc465a484b8696330a422cc8f107f31ec409cc65101f3144404cc3f100b30a43c3cc130ef31d8c5ff445b97a2116a22ccbcf08b1114e5e684528eeb2f2421e476388be1dd43bc8bc70ec62f5a3bcc77917c91dd63ba8bf287ff2e5c1ff4421972a108220acb9308291dee5c7841088bf200c22f877b171a1e1c5ce477b8ef62eaa401cb7710032d8c3fecb4d0ff72cdc3fbcb270eff2c4422bcafd084f0334574441f951e0f72066c76d019a115c2138aaf151a107a066c0cd15b51db653b8765949e298a1cfc9e5073d11a64f1839e883711a420d87651af5106e20d8d8288d311a43b687651af11db620d8d80869b0d3469e876d1a650d361a68d468eb71d6c69d876d1a611d6e1a68d448e5b1cb469c876d1a5d1cb61a68d4288cf119c3b88cbc88cf0d2c665446388c61dc465d446386963322230c4610ee232da230c34b1989116e22d84610ec62f7a230c77917d9116e3ba8bfa88b3116422d876317b9116e3bc8bea88b31dd45fc445388a611643b18bda88b31de45f444538eea2fda21ec43d08a61d8c5ec44538ef22f9a21ec77517e90ffe1ff843d0f0e2e9221ec77b1765108623384210f0e2e8a210c77b1761105623184150f0e2e8220ac77b175d104623084110f0e2e7a208c77b1759103e207845b00e22acc229440f819a2b7a1eec3dd08b210f42108ab087bb033456e439f882a1d6c1cf841107ba103c3bf472b8c6a18e431d86370e561a7c16c84450e2e1c443964503839e140a3fac49905b21c1412887188e1b104c35682c908961c32047c2e101a60284047474398ee31e435c87428e8b237c2d9874480d70f24035474b80021d2a3f8c2e105d2024c047470b85be1c2a3f7c2df09521c2a3f5c2db0e191a1647383470d0914e617080d10146023a004c0090a711fa616f859a8fcf22cc45b88b909b223822cfc0090b3d052609e8148880f101c46e446d85c211b23f2ca8b09f62a223e7c28912820a2a3e5c28d121e0a1a3b5c4c112d2131a360c60f12d6183205dc305068e027c08c8095017519fe33e800910b21efc46943198632239a295c7cf0a5516a62d488de8b5f16bc46f462f8c5e2382315c62b11c118b631688e08c5318a44704007800e19fa2d5c5ab11bd16b62d688de8b13162446e426584ca238a346c0010d190ff600286c086a30d441fe42b7856e2392253c303094d1da63b588e28ecf1d9c471405b80b2016a0dac0010369161e3b488e288cb000c23243138626239a2c2c2e1011d098e13188e284cf099c471426d84da238a135c26b11c5044608888de86370c6c4734317862e239a18ac31511cd043608688de81f303e446e40f381e6237207ac0f511b903de07b88dc8a2b0b8428a416382c623822c0c58511b9))) (q (q (ReplayFast.packedGroup 6 0x24740c44aa191c60b2454986930d152a7e255856312ad037e06e80df055d2a762f385df11c2065448e8188952f23741bc80f1005200ac2844431885a10c446e836f152d2a6e3c08a99966a2cf2323c64b0c8e0b6254bc0cb01e12a5633985610cb527ce35289f293171d9c4c5858695271d343a782c895230e24051810a951f238c11984a104d108be612822f184d07e622788550e2507ce0f981f9055d2a2e2f788e09513238445a852f0c5d24f6466893c89f72a2c27d8a88949b12bc526497391c6313c3018972951b035c543c19503112a1646e842d1507199c2114a81873e0fec118863f07f216ec57d4a7f91be065453ec0a7022529ee1168c1917fa301253cc34f10c2168c53746298c5226143134a77874a208a539c6c30d8e0b224e3c839138d29b631c84870c5528be1fa83ed0d6d21a6362882880170fec4348a2f15f22794536800a945f103c00549e593fa2b924decccd0faa333a1fdc8e715562ab41fd809711b911a669b89bd145d0e7e1cf843f08d126e64dc89e511c529c665187b3194129be6b9841a94db0f1403847698ed2238a535c0cb14d30e1c1b14a678b762b9a413c8e308fe1e94324439987320e244134a6581ae036441249178232245a531c7271359297e02c8493050d297645a87c71129296e1cc8389105929660e982930f95295e347869b0d1929560ef82d10519294e16486550a5a12924cac99511c1272e46e82c9082614644e5416189d605842724a51916e2782135c483090209aa527c4f502fe1312525c8b707aa0a32524c4f5086e25ec4b3c9670981268e47084871345291e2468992948b13dc27c88f4948713cc24384ee92d3238c34b84810d1518664b486189483120c2408268947f0a7413e87668d670b6422286b2947b237c428844f052a255251dc4f3090e13aa4efc2d10f8212644ef892e94730e241b14a378e0a1c1c21f883b01e128d624687e89467199c21d850894630b4442889d8945f214446f4a2d903e20644444a2b8d521fb2514c6630cd2142a513c1bf14412896428844f0e25288e380827d0dfd271646f803911be0e5c05380d50215258646e855112c1147e16482950a3e271210dc6070436182a4cec667133928860eb81b4943f11142e7498191c21ba44c045cf892614da286c50d11bd10163df84050f6e173c2324a1d8d4214021dfc3bf075e0eb235ac2d10d690236199833b03a6023416749c3988a317463789c29437238445a852693b7276c3834a1987960eb24b0c8dd0b66146c20389610b11285e03988e4942b16cc16c4a138b6a16a2508cd0311de26ec507cd150b1928360fc81f313dd1a46348868c941733f4688412f961a04bc5874a09813e0d1c2804a078b762bec3c343bb87760d42502c3430ba525ce62b862398d632021eec60912e6182a1c2c8e109321d043114157870a055c1ee4a03980a30622e6cb0d0b9a2c3a500c51b081b199c20643618dd20d824ffc81f1032222a4fecb0d02422c3a153cc77054e31e24e9c3430635269e39389a6929b0f4c0ef8283129a0a3a4e2c3b913a511be46e851b0b9a11ba0e0c8e3038211fc3774581938a16024fdc42508b927e658685c7161d27d61ea83c913c126be4fa88e08d0f1c9c4d741d98fa227ca0d9cc770d0e31e20d6c1b3035a161a0e0c1d90382161a4fbc839104927d6291836093e71a4c34649f18732237a100c20103f60aba4f7c13902760aba4f6c717131a1c624f5c4450e2d17d641c85f493d32c342e08b0e93cf33d42c688e91a0234544dd49e59786071c5e249b997861a5c5e24343868626e24f1c8b7092610740f4862c93c3223c4d0888c93bf1f04222849a9387234c47e88d71932236423189c293bb016414145af8c6a16ba4edc9610e0927663e0844f0e2d149e47086370a4d275e0ed85d293ab06741ca83d693a70b2428b851493a30b6423989cf8d3a1e0a2d7c63b11e906966378c8482d306940b485ae939b126416c869d0e39272e211817108dd2726419883711e9271e2098824938b25cc2c149c391d233644dd89c199d6340468a49bf8d52211c38e42ad855a0b3a4decd35073234da4ddc8f110ba0d3c43084250b4611724dcc34111e526de31c82d8936b18e425349b3840207ec1f049b1967a2d4a4d3c9a7131a26b24d7c439135526b622388510e3126ae41c89a98e02262c38149a7888e214438b49a588f2100230bc44f0c2d268e31c862c933b146c303499786820e0c19d49958c72122c31647378f76124c22784e4834710dc38087370346259c262499388ea10024c8c4390e0206942c1498f91c2148c4c0c6370c5d1806471849508e611fc300497b886e13d4262476988e60b6434a8768829304f40a488e092f30dbc20c448f891e10021bec37d06c525de3d5843b114525be305860709ea143a451c4810cce12fa0a4c52302911536330854c833f23841e980a7033d0ef645183bd11c51cde0d1817f09811cce39b873311e904a609488e08a4f149c317451186660a0c05580590a2125ae4208831105915362a6865a92430edc49040f991ba03cc49180f892b7238c0e1829304d9256606e80df081513c624384f309e1255e217836692ab1c4c38b825f0dc910ce2198366929f0ba417382ae9293028c2c2493d8ac22144411493b88fa13cc261492f85b2126434f871c8cbb1974493c5590cb5) (ReplayFast.packedGroup 6 0x2284305497d905a25f44114951913a177c1ee437b86f60e5c0ef895106692c7644e86670bd22c7a2bdc5790af6181a589c3e115e6161249cc8e504660b4449c4ad795ce1fdc46e8b17163227f457c8786927323940f6893895a7086c16c462f91c222d42ef8527136e18ba564c8df052a16921edc8df089e0f6a558c6390c6e277a54fc199032a18b2493c8cd0ce212b44934a95919a0e9433884ad0cb51e466408c830f1a318c41f452190a214822a3c7910a8d2a4633684f709dd092612488e48fd703bc3f5454f8d5a153a161c2c311e524e615e82b687b7237c33b83da913f11f427984c485f30bdc17c8742825b1eec2e74125824a04b425047eb88261faa43dc89f10f62d7c5b08b57169624e45a441b7898206dc25f4989801e005420581d505a20a0a25bc88b1312224a25ac4b5096e0ee246cca75149a055a46bc6cd0e4a210422589ec880b1114202469791ae1a5a233c4670d2d114e23388d8882b1054229440f881e2c6a46dc07116391a5e34b88da8edb1a5c676445b88c226e41cf83fb0ed9116622c89b908b6303a536c459181527c622c8c0886970d2c55844639936118a3a1c07b153d170e30188e3036617142e1874290b7216c4f84a5382061f44539420384060abc3d08ad6944f12b454a49f385a2239211dc1fb0476289a427c749159100264278008922f245c46e46c394da238212ac6c313e502c60698a90815302c405482550519278e4f188e093b30b9c51341d98d960762480c2d113b117962f28479120128fe17381db122907f60fe8b1282cb1b340b2491f8206294a0fac1f505ee247a4c5c44915a51b4e39786d30e722ae24a4c2ed046a06fc3a548d585f2252230cc98b11c509f613e88e3053a186451f473185ce090c0ed87308393071c46a81c88097120c02547f790ca1fda599c23314a918a631488e0965720e45114b2991ba10ec41c8506964f179c4454b21886e1c1258fc5190c0d2c5603e89ee96270bdc5104b119932118a585c7d309a12c2622785a4960f237c42481e6960b20e421d86fe96031d2444e8a518bbe294257ec74915f92a7e03e82ae945f1f1c517416588922a7a050c8e1032a02840b24aff88ee1fa24e9c8e706a2274a57ec3b91591108e18a831b012e20ec2114af7827a2862564c89d0bbe2b2257aca5305912bce17882f3055d2bc6481890505e20aba302c6050c0d294e07d80eb0bb6294a577c8d711b12bb611883f90c7e27f457c4aeb99022ba65588c95069504c65868131161d2576261895d098928562db8a1495c719c432d4943984a250c613485790ae1182570c44f0e2d0fbe1f788e492eb18b44ba862a95bf1774248899295bb031406482ae930b0a544114605930a1812541c8e116921e644e0cb5316d125fe46e843b150525061c4833912822b2a3afc07b11fd19f634b89c08b571d7c46f40098cfa002205ac333016a0cea292c8df0a4a21542d3897f0b552b6e33387968f032dbc3c08b4916a505a63808a2302d20b6256cc237079a1a2256bc1d5046a245256ac2f71235153e226854f085a0d9a569c54f0fd51abe47083d30d5d14765af864716c1025e04b851d11b92b466428d15193234042318acf8d2e33aa566c38906652b2e1c4833a9293034c4a44ac9916e225249fc289127e0a1a33ac0f7008619d2563c65f090212fa562c00305460b3a561c0a306652b063cf82d8957f227430346a78d4e1a32484c8df022224240894abd907220ba07ac8dd01ea025e04b88e68bc31ca4617413f8bc204fc4704a1391be19bc509436586ca0df209bc7ab0f66238c11982b682672c345878133026e0b3a358c4f30d612aee0e288e689d313a44b684ec94df02ac2978336923f08d40ed891e928b02e416748cf895e130a2abccf511d223c41a789e71a02345442e88610b46233c5374433896e155c225843284c7238c131894504c92ae618282d8956f238c44e896894e7071c539868c9087210c39289ec8ecf238c30c87669423239c2348a10938711a453889bd186a311c61789c2878b0fec57d88df11ba2b9c4fe83c516062c5a4f3c46913cd26ee23489ba90bf11a442f477994e226f41cf89b907f61de246bca7111ad11864de8a7108c1216623488588ee30fec4de8a71073e26e43b88cfe869729c41a5486587f621923bac9b90ee910461fd89b9073e104460d44539372114a2a9c3fb073e154c5bf445993721162455c9b91155103e1fd840e956b0fec1e240cd873e0fec066407187f601c23aac39f13720fec3aa8c66887b0fec4dc839f0879203e1cf83fb1372203a400c3fb073e200222bc3fb073e115a3b1c39f13720fec3b1445f873e0fec4dc845f18811e4e1cf83fb0f25166e1fd839f0b352ace1cf83fb0aa62de21fcc3fb073e0fe2118c3fb073e08c220fc3fb073e107a0abc3fb073e055a213c3fb073e109c5aa4873801621ca438c00b10e1212e1fd89b9073e212a478c46911e10d36234834c90c711a4431475b88d21d6a42ec46910b9236e4de88da91b326f446c446394e2118a233ca71193e119a558c9bd19ad1a5e4de8cd8882f1ec420b41c78d2e071c4714aaf896212cc1dc4aad814a16121abc35710761652555c2af0816076c1414a958cbe2a52021c0f1008603da06ac0d101aa0aba554c8e3038a0af41198264954f0d5c41d8594954b01ec03e87a09547)) (q (ReplayFast.packedGroup 6 0x2ab45ca8bd297ef01f403d835917152fd63e384810f5609541ae4bf38bbe22d44f04beb82ca2a825eec7ab154110c6225843106cd2f4e1c488df089e0d641af8bd30fe22ab405588e10716207c40c84b697a701f403d835917152d364ae84c5087e03c21adc35b11c92d1e5f582d8964717a42f58aa086bb2d6c21781650a12237c3358a9c86b70d6c0a283ab06b90d6e122838911be059403e807b0f560d641af835b113a12045ee8b8b05c2024c5568aa1152617744704191831606440c44b079662204a269c4d30d6213545834aed812e03da540c71912ca1c721aec35d0e85064e0c58193031129c622589568bbb177451a4a4d8e5e0b62508cc25184e08bc3998637114218224f3c857073e26e63018c4c91b70d3c2d189fa86bb0d741ac891a90c321842d1480f875e0ecc4794765890225dc5f680f0808f06d402382ae8cfb2c8c5268a6114ea13ec4074461969a2f4c33e445b96462934576434b969a2c8c526834a87f72d345268b2308b50e7e5a68a4d1646236c23089b9073e0fec3b28c908aaf2f4c2ab49c397a628424decb4d17a6270a4ddcb23149a2a023bfcbd313cd1de65e989ba8e5b2c8c5268b4d11b61de2234cb4d1646293446d846907f626f453889b9073e1dfc3964771969a2c8c52688db0ee1204e5a6881288232c8c52688db0821154e5268b230aa5230e5a688c28bef2d342fb40cd949a03323aacb4d149a2c8c46d875496632934591880e90032934591880088af293459184568ec72d345918a4d11b61d8a3c9ca4d0f25166e5268b230b352ace5268b2315650fe65268b2307f108c6526823082af29340ab463f964618fa213cb23149a109a439cb2310e5002e591800b16622d1a425cb4d1646293446d884a869f2f4c1a745a397a6168a5f8cb4d18892cbe5918b2e965b2c8c5964bef969a311a5f6c7ab087e12fa5f5c69f125e259438c4be9893227b236ac7bb08961c4a24ec6d5093a142a5f3c22b1799246648c82b697cb08ac28742bb83160aea4dbc637136d161604985848ed3182c36083bd0ed12f8e04b860688bf1eec512409b8136161221ecb23169a293421e88131286117a53ccbd310c629e25f0c7d514712f7e03988e4959b0f4c56641af889e06bc4aa4bdd8792240a5edcb23149a1e4c31f89e507f11f6e3e387da97b3237c22788510b51200e401841497af23740498bd586f203c216ec2dd07ad195e47080a70cad2a2e1e98a8a9287250c6084bd39ab60f546ae487196462cbc438478196b21e025e8c7210e4e126423d899f979a2f3a092c7c71121048e09181250101223e1db83bd1242267c4474bcf8986257c26345658c7a05b4470450f8bfa1f7425f816f0a1d030e2b280c311bd2f36303850f0c152ede049890e964b238c34a8bb696472c8c09f8b24953723845a58b5715352f2e5678d008bf720e42fd437f91ce07141bf4bc9900a1dd25e3c8e7038a0edc18d4bc5907e215a5e1c69f0e312f06145891305192efe5af816b16c127060b68b3516c22cf44e04bbd949a29d427d8230883f293420f4bbb967e2d4c5b94bb993e230725dbc8e30f5612043244bb58d961b341644bb3855e2ec602a8282975f23941f48938883f13ec20f4bad85be0b225d5c4930f052ea6472891d056d2b0e48681df15850b0e486853880571314261895d005619ac07842bb85760b0a5d3c89d0bbe27d255cc2a30f3e2ae2027c297009e1f3a5d2cc330eae30946138739180a1cbc28e8b93882a2da45be46d3984a1b4c613408b81160b3a444cb9311112e8e4b98ae894b3128452c8289009e0b3a5d0c52f0fd92b4e3e18ad2973f024c1894b9d84ca019c1364b9791c612045cb4b9b814a1fc21a5c8db06960fec4dc839f0eca325a20ac8db0829116e46d845a8eeb236c3ba442191b61082454c8db11510ffe46d83fe887b236c21e480f91b6203a22fc8db08bd2e6647383b705ca0c6a5cbc8e3113a1a2a5cac67711c12e4e4c388928d5f1abc09c88e09723239c157809317212ae655c82ce9723239c4a786a106312e3e5c786470c6e195a5c7c2d90c8e18e432b482f90a20a544174b1d8f8e211c41647378f420db41b1408585120a1c3e081e10e39020e042808301ed0ed62408b1c810f01dc257873680d7077c035808706650d461da8350930b238433b852f090e18a219fc85113090126053833e808f011c024828288931144224810a80c70a340318282971b0f241ea88909717102c15788ff12352e2641d836f14462e1e21d88dc970b1eac21d84be918322743a4888c8cfb301460f87571172311c4608c5b118a31bc5778c8511d22c4433e89ba8cb712b432f865a96ff040c07d88df089e2b225bdc79916d92de62248b3a96ef2c342ea8b0e8e73309439c8c2696e72dac59a87fc8e6f19dc39b4b71864633d25b7c6770a5e18ca3b4c09706250426084814f0ed12d9e23c85eb0c0d2d96043833c8113022418d4b6388da0b225aec66b0c0d2b360538acc96b717a42f582c896ab177c52e4b51815614a429688df072e0cca5a7c3bd076e224258dc8df032a035c27048db971619ac5c4407191b601c44998b0280e301c458d4933961a2c3c57d893315f12d3661e824918752d1668483491a152cee25989569673179c44e8481012e197c303411f8d46112c164411b823e046c4794b3788ee100258fc8f50c76) (ReplayFast.packedGroup 6 0x237442d832706460cc4197831b11ca0e040398c010d8a1f1c3d58393018602fc3ec8869154e237c5cc88831192231c18b844f172e025c370846d09361c243db84d287271b141e4813d113a11e45fa8393032a12bc551866b04f50e4e122813d17ea227424086c5095e1d0c13d81b50cd60acc5518283033201643f486fc87030f2412283ed113a2bdc1cb838107260b4452a88df049a0a0c02c825d07da04f424087ab02ca18644738b23053e1fa44078aa103220b841d744798fe2239a1d7c20119310c6e47288e1065e0c8c193885b18020c6c1c1839511ba238412283ed18020c6c05f83c909021eac4738315075e0ecc1de83b70b0e0e8c0c988f305960a7c146431b91be0f6c14a84790bb90c5618a88e6845f318c2e0822f190a30bc5888bf1159e315c60989c281e703cc07a8ca0862b0c6c4918314976f02f45db45e5891a179237ec8df02ca1bf2382c6950e421c1265dc3bd076e2f9a65cc89d172e252c3b74b27919a2c9a24ec49d1452182a37ec8df1802113c37e4cb78252149c16c4cb587ea0fb444e888a996725b40aa4cb1913a2fca657c729182932b60ee82c8914329145e744d3890220c465684d3148a22841154cad89022f3c26286630de623d4450868a99571e645a54ca399461dd24b7c21d0f2100ae46e837901262f5c015866b12dd32a633588ce9937298457388dd14ea13ec22d4bfb817a2fea64cc0c50192326c56e416d96962da45b98c990a3905ae5af8b610a3a05b40b5878e994f1db4680472b8b5e1edc3954ca580ee2392651cc3f100932863358604993f27a41174a4d984a309c39c8a4c993b1a940fc4c9b85021e4264cc9f90c7d13a622284e8992f19ac284416f82de12fa64ac8df15f627f422b4c9391b2107c0368a6099232b9c46e88df15f627f462445e18bc22fc2647cc1918a1322e3d584770d161dbc4a58b32991327c4230453391be23943a181650cee000429985a905922dfe2948b7e98ff08cc04087ce97ab23740148bd498fb14cc2d4829498f7246c3a14c75846602041464c738fa214cc2d483b898db0ee41a3c2950fb10c7618f831d068e302a634c0c9018a102c62f8adc98cf2e042104c6597361d0a310c07d081631822e4c5c90d62188258bcb171659318603d874318bf07cc48d4c55818a2e6a5d9c40b1765314e0ef840b14422eca5d8c3f7161d09361268bb098a330bc5f84c4b913a17ac4454c498f0e18fa35ac8e5048a1ad44724c4798ae31aa1acc7ab06b1260e414898310591de6631822f0b8230cc4628bef15de316c4748c6f0ef1311631f8b3e988719ac2418508988320b441d8312987f18fc3fe4c3d99fa168c68888590fad2ae663b8c79054e2ae21c5c487071530ee4fd8c3990b230de3eb85a2985b202436988129857085c5fe4c29980e30623d1c7ab0c321a2c3d186f3148a131255cc7a515711bf646f82950df9308e1198ba898431ff45e44c1b985e2fc462b498993121d0a277c5a1112906b627981ad09dd305e5a488e118121e644024431961a2c3c0998303086130566318b5716f62e0421089f116a62da445d8c1d16fa30cc20a8bef180a230c60c89bc95a32cfc541477995a21de2609cce70d7b31ac57541d1851a0a240e886bc981f2df420a4c0d8c7e2cfc5a94c0b851a018c4a24c0994c229d427d880094f331bc46988fd15de263658888e9159e340468a885d14f11e460ea81b48ecb197c3b2459b95ce23746408791054e205c40981331012166c3ba435989320d621fec473139a0b6424c898d0d2a0ff2601cc5918d61e444dc8c8097ff1f1c4668bfe98031f2412a4aed8c1618243358aec97ff15645484bfb82822eda322c64509391b0628d86c097f322745aa4b31966210f4409822d17f92fde404881297c71a4c3534bd38d4a2a025e8c78b0c312c9e44e8b26972b1ab436a456596be15945b04353895e0d4a5c5c667133a178e2f182d8966f1a7c38a439f873e1d8c631878d10ad229645288928e6730943998c268d3710d427a876a8d231a6c3484ac584560b621a9c8e506a623740398976957b290c1644a918d8a2af2493c5ef124d290e16d870c94770e8c1894a358be2190e29485148423237421d8839042117b618d8317077a2f8a2a7c0cf0a9d16ce32188f48b1323742d9851b0b1112462f684908b6f23742db84350b05113657c844d11bd1ace3e088df052a113c33b859d0d7e121c3568a3c82df05bc261449189222cda226c7930d650d9e226836693531d6c53c435386a6239a46dc34d0fae236a4b2c2a7059e205e63b82a318f11ace31f8a6708b5172651d86b28b8331dc63c82a7158a06ca2d4c4771469159e33581888a4b237c2e08524886317042e382d88717053c0a586b109de259451d435f96be2da21adc6b109850d4e1a988e486b326a421b856684f71eac2408509086e086c4cf8bd10d2a2a0413d876e86a70d4c3a6874f00fa01ec257835907122e2c46f82e1052a2a4c3568a7086a7120444e8077095e0d6c1a9835f10b62e5409f817313c227fc1c3838911be113c218881d118e2f4c09c88e10cee290c1c589550b52186c31287b707ba2a4429a85c9012603da218c89d06b62e5409f89ff02e61204257888b17ee205c0498139086223842ee83b897a701f403d835917152e5644e807d00f60d6c1ac8b8b0712237c1ac835f0126)))) (q (q (q (ReplayFast.packedGroup 6 0x2fbc45c825d11860c545b889bc818f00a447285330f5612041e9889d11ba216c06380c3018a032420582910f820b4436289010b2a289437081e1172e1dbc473894b050e015456e82b3147d0a4646e80290a66031c47280c50192102c0618165113a00ac3d5848107a6216c039807b095e05ec3a18aab12f600040ed805916b62f0457f8c6d11ce23244a786c506ae165441887a304ba252c18a83130ede0c8404b8695171e1bba063c8e500f601f406389470566158c1578b9b11cd031e0c88073018e2e6c47340c7895e01f403d8165113a00ac24083d310b61d0c555840b0002076c02c8b5b051a2bfc636829511ce23244a786c5048e06d42ca827b056220ec41887a30cd609741488189018e274a2cdc22b1646086c2f145639236253c4734533923a23921c0c8df11ba01440a68907017603e4308803f059d091e1e981df05a2091c62942c58f56120444e8283051a01644a5876f0d260b245ad8afe848f07ec5d94217817e3192036c8df15f627f421e4029858a0e045738ab500e221c45978b35168221ec5ba83ff11c21e645a48b5716da2e042108459017232c467a85df113a352463188dd1a3a120447280290466091c1218c4d15ba239c66f858d042e304439488bd0bee32342998c8d0172238447280290466313410b8c1115ce2ad40388871165e2cd45a0887b16ea0ffc3cc8b4916ae2db45c0842108b21ca445e85f711ce163466f82c5196233d46a48c631a3a01b447088e5005208cc36287ab172e1a4c42d86f50b2a158c63e406d97fa27c460e89bd1832301420a8b7d15062cf45968ad711b2107c0368a608a67237c57d83c513fa2cb459e8a83182a2df45fe841506f229b43418c1d0ef226f431b821b18321bbc3358c07012e2f543ba8077182d105e3eb8bea842f02e444e88e111ca00a411988e70b1a337c24087ab04562e5c62682c515ce2ad40388871165e2cd45a0887b16ea0ffc3cc8b4916ae2db45c0842108b232c467a8d4918c6237468e839711be2be464682170d26216c36c86f50b2a158c63e421797fa27c410b88d9083e01b4530421795ae1e1c5968729167a22ec54185f716fa10546028461183e205c4de843119461dea014c2c515ce2ad40388871165e2cd45a0887b16ea0ffc470879916922d5c5b68b810842116405c8cb119ea35246318d1d11ce337c2c6802917fa27c420b88e107020b1444e85df11ca1eac2408ba7072e0b4452a88df043a25bc15b84af0e86059412b8a47042d105e6088729183a22ec6198bef118632344de8c19180a10545be8a83167a2cb456b841f142e298210bc2e1154100ae46388350cd2105a014c0b911c20e0416288e70b1a337c44e88e50f5612045738ab500e221c45978b35168221ec5ba83ff0f322d245ab8b6d1702108422c8cb119ea2e9c6a48c631a3a14cc46e88e70e62177c0ef82d103da018c0148939056e08ac03d8621095e085c56e802a8a67304439488bd191a329446c8ad7165a2cf45418b7d082a29b460e8c3317de230c4de8c19180e1dd440287fd142e326a162c91d11c900a64738379058a00a40f6868304520862151c2a30c31134e3588709098911e624686b28703239447382e705d21d0a18ec8d9083e01b4530431b80f601f44a788e68173237442d831b19ea239405c831d05f60bf43a1431d863a077c1c0431d8d8a0fb409e83c9113a091446e84810f560c7403980bf032a0624257866b04f612fc2f585e911ce10bc4818aa0863b30446318af911ba0fb409e8077048a323427d87ab09022b9c55a807110e22cbc59a8b4110f62dd41ff88d915ae2cb459e87811702108422c8729117a29d468e8073095e298418e83c9048a0fb446f8165113a0eb424085dd0f5614cc1708aa1076e239a18ecc9b12f62d2c5dd8b7d082a29b460e8c3317de230c18e8bfd180a30646178bf118ba31bc46988fd1622119c47387ab09020f2444e858d120623a4626822b18ae337c28e8c6b159e166c6808ae91a2a0d86673885d19fa0d34688831f869e30ea18ec07b0c4231a45cd88e6859701642ce40b991ca237423c8767059602e418f83a3062902e646e885b0792239412288e108f20c6c3b382cb06c21b142e988dd017e05143d5848111c209141e48073095e05e40b98c610e8625ec0da82b30506018c14680590172239c483831d01f210fc01f889f0c2219dc22789af0fe90d8624085dd0f56237c3eb844f02ca0b24349836103c207621b0c677090232e426942cb890223842ee83ed048a0f2442d83ad113a27041c1839507da0f2412288e1090217741d6889d138202fc03985df0d8a12bc03b807b00fa09ec3358aa303320b2c0f081db15021d0c3a089fb05850b2e1f680bf03260f24122889d075a0d84165880f11cd0d8647085df09020a0c146805904ba168c1b085c893f7025c37749c18f56237c33b844f02ca1f5c1648aa103b209740f084d28faf237c33b8b7e8ecf0bec17e87428dfb19dc2ce45a384fa1e7c54082510ecd134e3e5828d14be1f0429b4479848a0f2442d81df072e0b4452a828300b211e40ef83ed048a0f2426989b3028a31ea269c8e711c212042ee88df02ca1eac33b889d12061864345822b135e2a843d2869305b22d442218ac888f30bec17e8742875f18fc00289c102650e4e61e89fa86630d3442c834f0fae11542d1841a8637) (ReplayFast.packedGroup 6 0x2f222abc75513cd0c5e416874d0e9e0a543a48c631332239448e812596ea237450889fd15ce2ad457d8b03162e23845a4807116862d5c5bd8c67166a2cf45418c0f14da002c43d8459072e304460e88b907123474473858d19be177c3cc8d49191a239418e8c911232301c3ab8c190f462cbc6528125118e23245ba88dd142227f45738ab516062c5c4708b4900e22d0c5ab8b7b18ce2cd459e8a83181e29b4005887b08b20e5c6088c1d11720e2468e88e70b1a337c2ef8799191a23941bc8ca500e6326c33e89190902301c3ab8c190f4602143bc8c6f11a623f45778b11159e155c4e183270646339c34183170bda2ba404b866313b90496039867d010a230c67a88b502492cbe5fe83af15fe1de42d98c6f15d2234c47e8ce715de2c4456789c2905b238458085df113a27fc014480190021e645e446fb8df620b2596c8e716020b9419186a9137e300418a87130e820ef40ae8cad0c11204e3948812964f1fdc58b40f581f203d45ae4b2398222d244708bfd195d2c661f888e483f707ec3c84b1393d227e45234aff98221ca45fb4aed967203c256bc10503652b263a7874d110a22041a34ac78f3e2c92561cb3d150528be45a8a2e942328443a6874f10b6238446f8ab382ca2ac63eb82c88f97216c47087cb15622a22557c6c506b1284646f8a1111ca2a9e04388e08963177c4738b99076e0d2418980970961132623985c509912a763c28481099216bc331860a901f07ec4074a1186a600a248ccb49123223824eec5b31422204a3e5c32f0a760cb44ee42cb8466097414687cb05960a1a54ac0530f9d2a1e3d58b9688ab115420d4a3b91ce024c51d85848bb718f436c45178c6e176c28b860894f305045cd47698902197c3b44a7390062ff46444a71895e19ac5e746178f76185a52fc6a90f7607e2529c80319561052523c499168d11fe23f8bd0947f01dc4724a17893224bc222849a93f7320423149d38b66118a4e0ca6d183926be6418462931b120432f821a92e712644e6844713d911de3fd80b8884b109422e424d879a09321afc4770d1505b60b6835e8b7f2a0c60745bd8b7a16fc47a496f8f5610bc563494d82ae1e1a4a5cc1d128f30cc3ba45c9857a1722127c24f0e85219e6748cfd1a2e21741a6842510ce1172493c0bf150d20262ec865a8e7331440428739101214745e4412d889e19dc0964919966a1e646104867986e21646888d130b1a337443348db97fa0eba46cc79f0861230e3bc8a7891571a8c0ec48a998e23212258c6ef0c7218dc1fe4135961a04d458743af8ef61ca462843319a220cc20b6cb4b11c205b41d78b72892312c4248487197622c32407c24f14412016008800d15851fd600a801116250b0e0a28011058519863308926826f04dc47246c78d8e12ac5384459915211621ffc3ff08b11fce45488aa8fd70ffc4554455869e1152212c34f08491e8e5f788c28ef32fbc62e477597de316a207c40f165d01c60388b2e88432e0c210476796322cb237ac22b1715108e18a84228dc3261c59146d987ba2bb228fcb5b0a3d01be03788e48d77211c5ff454f81d6153a084c1530211157e2af8b788d670db45c44669819e1faa147c29707a608cc168805103be0a3a311c0fd14a5188607e810314e5179609f8a9c8bc70b8c060836f14710826364820885e70bcc5fd45dd88ea17722e4c91911c908ee173823a88671b1c21940b18162237a0ecc74d03b108d611a8a3e8077114401d45b3980625ca190c3210ee9168e0f98bfc86bb19541ae41cd94ea13ec42541b5839a06d22b1cab30ee9154e3f98d0a8a672bbc642898c80c3057c03081628a1f2da440140b981722eea0bfc17f0ed510562a98414878b1aa45ca43938912129a1c0cb5f16c21aec2d9435d976a2f8c16443578c7e1fea190cb3515650c6e5ad88c0858b3454151cd110523217442c88da84f72b3c6738d0119fa3454688885d066100a65ef8028848f188c2314217878a2cb20a6c2d11299032656b8b2c810b30c45f8402991ca00a442d84810cbe1eac04280290bce2394122802911ce03243d5865f09020534256897b179e0fb465d8af6829b00a447380c910b605344704085964e22742f389f5155e181c30584bf17ca143c21782330d2a0ee43b789a51916252c14e80590d8a02120a6c7ab0cbe1204256850912f617945e7842f1976233459c8a9518e61b2c62040c98faa0b9459340c7869a33d41a78392817332ac5b440298172237c1cb802910b6031c472894711ba0e5c42d807d095e0acc06489ef0636246a064c7ab017e01cc24086c5032a2274551866b04f60d74000821711cd031e472807311be065446e80bf09020f4c44e807b00fa12bc063813902e627bc2058aab03b62f04473838105260a8a063c6c50f56120444e8aa30cd6142413d842f0bd20d7459181d90466078416240b9805223940638139027602e44a3807d0e860acc2b140b991ca01cc0b28ae7156a01c44388b2f166a2d0443d8b7507fe298420f8ad7165a2cf43c08b810842116401480c7027204ec09f80b911ca14cc44e802b09020f4c6a48c6311ba216c68e807700fa12bc3a18c9b08162aac00081db00b205440a68bc115fe2d2c5af8c6d052a1ff45dd88e719be23244028b7d0b1a253c6468775082a1b141238c0714da16546088757183e306441887a30e52)) (q (ReplayFast.packedGroup 6 0x10bc17c816511be0e24299883b0dfe071c06b81fd0e86028c508845102ba1124088817911aa025c0728a84942334740b288df0d9a0fc433488dd0bc6239a505c6d5102a1b1a3b4c76905a223923b4c6d10da90f1642383c4821f043c08980370ed124b6089804102150436496810c8923124406449f78ab227da260c76b098e130424187b304c9281e58b85bb0191279e57c88df11ba2b942dd8c4893c72d9419945898cce1622143c1e10d520a1a4eec3e911c902362708113008202324e1c78d189d09ee63188fd162233d466f8acf1a02239c477858d04f5216605c8c0e896330dc47b84b110b126f66418ae8921306dc50a474b91be241c167809f12110a7614e87188e77239c1b785d3973e239a24fc119023a241c0e985d288d7025c24f43d988d61cec1ec428985fe1d2a0c6c66b031a12fa033c06700be0a22248c86511be2bec581849093072cf454d8b5916f525be41d883901ed252e168892983be018a2e9cc0b0ba502e620f886516062c5c59f842701710bde0ed82f71599230e4728b3305a208cc12b82b690971c9c590456388ae294a099cb4b0ac504be5fe8afe824f2c34587813311ba16ec46f812f024d0eee362884707751c4e14487c10e250eee35487bb0e250dde1bb83ba90271b1441d836f163918ce45a84870c651cf61b98a6a8a9b0dbc535446b8b5e1cf41ec44298f5610ec25e403985a200dc01c840b18150f9647080a708510f1e339854c86bb10ec2c142d788d60d72044c0890625090e16b83c707c907ee12181fa900b01540af47cb8bee23123b4c09d059d180644e86008bdb0f4416e45d987a6077c02445498f5610ec2a44553814e2b2a299c0d707e20d8a093c127059d12d66028757183e1dd445c8c6f0f46234c29944b38eb612c62c68d1083970b3c1148037044d072667a858d1415036e0e581c881a7036c0694491888211de4f28b1680d70f24035415f91c20f2c053815e88c70dcc20c44418fee2c5c5038766865b0f24402427b98c616cc47e8ae908c609ea12ac5531a11034e06982ae845f2cd459e847682c31f3412a412596d21082063cc5f055d01be3628a11072e031c3a4806e810b27c44a5406f90b6021406388e102c201bc1fe849102490586117885b010a0d4c41d80c702c2260a063c6c510b602140638353065a00a2117c6c5018e216c0428353065a08ba1fec4b312dd0cbe20f8b26865b1d3c3a683a50cf90b2e249862c82c3238445b86c50bb219c424987bb13c612d44d18161139908be1a98a11072e1b1447080c710b602142ec88e705ca00a43b484910cbe120431b86390e8217b44f6834907fa1104092c8cd15f9031e42d808511c2031c5088388818f2c04014874f0e9a0e9447088cd0bde19c432d4085810a2474472408594220e2404280c7062e28441cb8389045e1b140638c8d11ca2cd446e89fd15ce0c743fb8b17167a23843cc8b49156a01c45a08b5716da002c43f8b7518ce116468e8d491602177c44e824918c604944738cdf0b1a2c8c67a86770f9508be1178a11018e0e240428316845f28441c488e116023294631889d0bbe352464688e516ea1e645a48ae7156a01c459a8b4116ae2db463388dd13fa0c743fb8b17167a2a0c6078a6d001621fc22c83971822307445c8d1d017e239c66f81250b1a0de4080867700e6326c24089190db2301c31c86370c7a1d5c60c8a4d01761e8c62889bd0b821de467a8b71118a31bc193832f065a0c54577822f05963132063cb75063a021425888e114220e2401480c7160112c65fe8a11071223840148b0111ce163466f8c8d0f1a1e645a48ae7156a01c459a8b4116ae2db463388dd13fa1fdc58b8b3d1506303c536800b10fe11641cb8c11183a22e45a98ba50f461ca46028c1918a21de44658aef11ca204c67a88e90d8a12041728d1d0b2a20ec5538c9112322bfc62c8c71190a2c445678d011a2a21741a68425186e21646888cfd19ce2ba46408845189a12c4393844513d9204e508838911c200a458088dd0d8a120447382e506460c541de83b70c32177c015859514ba20c44648a9c818f239412280c68cfb22144408822862f221444087d8858b30cc3d14085810a239a129cc4d107d0216042874914220e5c5a488dd13fa2b9c18b8c930fee2c5c59a8b3d16a62dd44708ab500e22d0c5ab8b7b18ce2a0c6078a6d18223074042825317fa2e94602800b10f6116445c87a319be1634472838907da3234631867d00ee29843948c11183231443bc8c6f11a62bbc47e8b11159e23ac5fe88e10f322cd468e8b4915ce29d464d84fb12322bfc2d98ac915d22bec67385571a0623dc162467d80e62392129c8e504a62844063c92911c90216472807711c2284418b839711861204530838900521e3466f8b7511ba27f45738c930fee2c5c5a48ab500e22d0c5ab8b7b18ce2cd459e8a83181e29b4005887b08b2304460e88b90f3223941f68c8d14ea326c09687bb0bba13ec48c8afb180e19f43ab8c19010a204c3d1877918b2232c6388aef190a2c4456780c7048a270a063c8e70b1a23ac508838900521e3466f88e10f322cd468e8397182223744fe8b4915ce2ff43628729109632045748ce71a0634542ef885d165a031a4e1c8e5142224a646e88e706f20b9449480bf14763182461c07311c920b660486828eab12bc1c546838f32) (ReplayFast.packedGroup 6 0x6140be84b902ee120c0338bcf09aa197446e804b120e013407c86110066083c011401784d2005c3b488df0cbe194433884d509c6255c47083e5179e023413a847509b214f200bcb35045e108422c8269052e049c57d88df189e13346a4860318c613ec2c68cf50cb6197438388dd15ce083c103856317fa34745368cdf08c100160c1818711ca01dc039809b05620acc15a807b191a06140be84b902ee1da462784cd1a92180c6318a61083e2194038800b09f629d40668491168621ec36481e9167e1e043bf80170ce217bc00e801b004200143c582930f86074c54783bd0f9e292c24189810221007633088dd0ce21394483801c89cb23744838611007e114416784e5122e16ac246883b0ab11dfe4708b4b07ca0f4c3f08bbb011a30442108d1d0e52116466f88bd0bee2314577877f159e2c446428c6f0eea30cc60e89f117fa07cc5cd8ac289d71da446f411180b21ac4275401d81de18442288110802f005c00e8297151e017c3e745598772296a01fc0f9007e184229ec3b9104513361db8496874b0db4534409b8bce239450888e30306026c2b0855911be237456687430469026e26683a501fa239450888e3030a060c11a874301362374561853d11bd026e566858511be02ac339809a899b15a436343a5899a239403d807d0d8a233450888e3030a060c49e88e5030628742ac83a511ba00043a180930a71287647288cd1422238c0c28183097208d43a18ac3176e238432f8a82927b237c3398561078e24f4227823511ba28ec50e4b23959a2b0a247c7d30772144c2474b2182460e741dc4aff830615641d288dd00022b343a14123877a0edc445410f8246043a571c3b7046e2b8a561c8dd09fa198404b8ac295c70f341d64acd812614e2565c1c50cf52b260df81fa92b70b4409b478b91c608cc4ad457786da0d4c1b141b992360c2c4eb41b5837206d21c9c4f30f160e4a220c5090aee2a5a20ac45b166a1ff420f8441045e200c20a85650a3a00140934ac3921e238255dc2d1056d28465ef8a11030a2ce43d584b902ee22743b285e70cbe263441d893b155d2aae5f68b8501e1284659c88e500f601f40c2818315562ce44668731055e284440488e09557060c2b088df0a721d0c3984a11921e1da446f409b889e2842048c09101352a9e24088ce83d32bec46f8a6109f62f6a0f2c1e503d10fde5878b0d16be2d842b2864b07ed07a60f4860c900b2014470472f91c60ef455d826281a73064628872f184d000e2b28002811b237c053838905ee0144069808c953b0f4c55544b591c6313c30184b495230b3c34088e685032bcc15782810f2306f43c844978792125a543c85111be076c26c4a8580aa0f92481c23d120525c6039807f12ed140605185009217090c03988e4848725dc333848112e210a2001c7990a3a23840018bbf059d065e0cb838d04851d1e3e48746822b04a42938385168d044e46f811312160452541c5ef15c529f61f083ac905715443e38849105529de09e8b351585160646e8551142a1602535c89d0902182a04fc08b013e0b3a529c995093128ee0558a108d0b174c1574207840e081451d88fe83871a140e1484d908221342d74a3b8146287251bc1f70a65289e393849a943b0abc3d085849423237c42885a4940f0ef41d0889093d71c9c4f549f785c62872231c46311b9276e3e3884710451ce63e3884714ed0cae195810a8e5f314439c872f184926ee57486031901070e47382cf0d42070a429c0ab014e189a383c8dd0186158407c891111bd167e46683b913ed13363e883b908960442242c3d3176511c646f844f10aa13321f1c85308e10b4e1f182d288e31efc2cf43d791be0e2453e41fd83fa1c1a169c2d307ad100623884850801266e0ef88f89263030451c444d883e113222dc9bb08b62372207c40f161a01c455a8ae715ca24c4587410f821e237a063c40b018d105605c841487f3276c51b40b987f202e242cc3f910b126464c888dc8ed3179c3b446cd82061b321e2c0cf0789044606781108bb30dbc47345898b122372256c3970bb10f1e25683c688c707bc231447f88fe238a4baca8711c5202633888088e8f1d1c5f147f5801a1fd20a0c2fd02822ab2445c8911336222a44dc97511c10a26125828882c31d340b0402b913600aa407c2fb101d0b0e00682c2855b0ab463b4491940e1242220c4410191282e00d8017024d279e010801d024d26a63758bfc9257237c05f8a7e91ab130c3358b4c89b3216c42383d309b11f0e1e9868089df15142774659907215442ca4305860a1962226c44d13cd022e089892d01151df64288a9087870f0c2324769919a289a372cd111a9226a219ec53709121b9219cc33d12560ce2366c8dd082620e436645d58e4e11921a1c5d50b050ae615f82b90685070e0e18314855b31e415382ac8d3b1a74282475d8d620b6424484ec8e07237c0cd875c8dff147c16c40e58efa039212fc25104be1c0a36ac75f00f601f43a187a112291b3628c897e8a9b0b8c1f881ff0a9911264288be881cb239468e844901ca144c170875e88931d2447188e501ca144c1708743046a239a0fec95f0e05057623d87c282231b341d28b3a81cb239468e80e50d9207fc36a88150d8d03964728d1d0e92238c12480e51a3a1da440a86c681cb2ea43d982bd0d9a282c36688e51a3a))) (q (q (ReplayFast.packedGroup 6 0x23c3af88df147203a41eb44ef876a2a4c3a7874d05b61c32276c8dd076a1d3c3a68a9305b61c3446e445788ae04ca275cc1118321782272c24515ed108e18a8b870845138e36786a689b72b3c6738d0311d612c2099c6830265136641987c48963239c66f8ce7141e21741a684b108a913563b8872d1a25132e471868911cd073e0e788de898b091424b40c7818e2382260c43b036d12e64fe88de896b277456c449b87aa0f24446449193ba0bd41d6448f91c61d2455b441d91c219dc294841c88d717cc2d44461917e2eaa226c7ab1095111e36481ff0932126c223870f142d111e36481ff0932211c38e44418932126c42a8447125d10ce15582a902350ff60fb83e906c50fe63e08ba887e7081411a43e393de2e6c15743db92ce13121e3c4f70cc62a9a1d2c42507e611521c9c52909b50d760a9864686ab31dc3ce8c78866f1eac08b410d821a042a182c8e3060a0d4a196c52f0b610cae3e883b90fa6290a165c8b705950c160e3868a856b03045f0836f11cd0ac6471889d0b0d0ab646f8af90b76069a145c98318cd017e46f80bf00bd09d61de8a070a862782134c9090b05098e27c87b709d9087600288e681b711343fe405d80be237a02dc3970fc2278c02d81cb01b60172105c305055908265a58b5283f322e445d8943183907a60f48a7502ae03240c181aa83d301dc47241cf90aa0f6a0e1c41f0f0d06c646f844f0cee13c44aa4121824216c20b6c16d181d06ae5ba8a77181d069e5818b16830f237c3378596830b04f4493417d8362073c2cc417791661d2444a401d8aa60ce419b80ab10b6007208bc43b165504461cb832c81f307bc1d240c78cee124c31440b196ae2db2057c83906b902866088729191d0276471896906a5026e428801c810707fc4ad4069864e0caa033c8491741017e04e8119022501363628a16809706ec0634043888a289a01bc037023a045a01fc00511cd00f646f80a3072e042a01dc8dd087615fa019c475176900c623e8392805f02ac089402d966a158a002c00511ca01f403d894e804b13d421b84c0804323741bc802080472efc3c7851c8043237448b89110942009c07c4005919a001200ecb0911bd001600286bb11ca00141f1802100e601ec04d86c9097223740118097012623fc00e865f0bce00ac58e81a710622f3c30388991489008e0c2800511ba204c423817d0306026c472807b00ee008c01080730562009436484b902ee03c402180f7041e00b4018803d007600cc107802d005e082c46e86c905c200542c282090156020c05886730abe113c07f8a930b4a14942d38a8f0c9e171c2418bcf09e6291a019c74311fe007405789db163a1d3c0d581a70f8e20d441883130c9e238c5e78631169d008e364804a8043239404d807b000a1b240c1817d00962394039865f000a061425c8177004225c424088dd17da204c576402191ca00141f180730cbe026c15a85e705620acc3648185030612e40bb803f179e13dc27c8021009a1d7c011855f0866237c46e8acc8047197c5e785e711c6223c3c582e100660a5c5ce805f00ca008c164839d0bba264c14580a1099e07840fc88de80671aec019404d963a1f1c015883109dd008647280730972197c01f8bcf01360ac415a85e7000a238c447878b07c61b240c2818302ee0084134826305c20a5c011803308760f1c21988df059217744c988e10996133c487846b0935012e0ff8201043a087c4ed856111be01a429c403f8136239415882b50bce0014471888f0f1606140c18177090611d4520802104c60a5c1708023059210cc019c8dd1026024c33a858480471f3435286208043239404d82b100f60014364874311fe02bc58e8263167220ec189401d80f61b243a188ff00021ce200dc47b179d001646688e5000a006c2b486c68037006c471809b05620ad403d86c9030a05f40bb801d012e13f404989230e8623fc3b485e7073a02bc590859f173a005c0e1401d8036238c04d82b1056a01ec3648185030605f40bb87690bce0e7446f8b2116461d0c47f80af0b3e2e7446e80170d55001632f8004803701cc04d86c9030a12e40bb8b390eca0ff43b485e709020e7441d835511be123c57f8824802f237c08e803e800b001447188e500e612e43d5893b030a05dc4b885e70902227459c8a97155620ec4c68aae800b2394039809b0d92061425c8177000a1eac4b8865f0bce12043ee889d1492237455f8bcd1672110434a872107f1001627580050306061c04d88e5056a1334631807314c2107c03b84fb14ea21940668491056201ec6468185097205dc00b83d507a62a2c4708b490cc2326c568801b0906298420f886500e2002c27d8a75019a12445a1887b16ae2dec21084590cc22b9c46e86711a92163467a87690cbe1e6446f8afb179e337c10389fd1812133c68e880310a629b425a85850b45006e530841f10ca01c400584fb14ea03342488b4310f60f4c4708b4916ae2dec3308c9b15a2108422c8ae711ba313c2668d490c06163467a82690ed220243cc82970526237c57d870719be049c1038c09041e347453940178306061c472807314c2107c4328071001601dc27d8a75019a12445a1887b01360ac415a807b191a1b240c2817d097205dc3b485e711be07a43408b3f0f02005c47280730ed2237c34085e70cbe026c15982b500f6) (ReplayFast.packedGroup 6 0xa6c087830711be14ac039866707e207fc4ad843b00fe0f6c25f84750aa22ed4511804b0d610c1e0ff83910a65043e1f881ff06de254c1b588dd00fa01cc03d895b060e2524119820301be27bc4b88a330906043c46e86671652025c556410f91be0e440ca89250bda043c186830f04cd0c1e1b788dd12e2238a14dc1df070e0b8c14d88e51336152418381fb0e8515262a481df070e0b8c2af88e507e20d8c4ac899b0da91526471838705c623942a688dd13361d0c39881fb038e20e42a4455f83fe23922acc13d0969154e6228a670639152e1f582eb06c50dfe04b88e7076e0dfa2a1c6ad12f9085e10b8b170ece24cc0e1410d821a237a20fcb35083d10e61ab841f9726107c3cc8b4b187d03d646e837901e910ce2198906868710e41a1453f87e214fa087c10f11bd14f653a84fb0f2514963648ba8821f0a5c149810e85830b043d98a32867315142d08890854330fc4f2833e85370e1c19c411b920e0a6c150811a8a3b0f1454d44f1838630fa277cbc701122512276cb53024913965ee88e2817302e458b876712662532271c0c916061d9c1568ae712990cbe46e8ae50b760cba25cc31d188a2b9c2dd84b915c903ce43980f282670e4c1e2887b00b604ca1d0c393078a21ec54d813284eb0e8413a40cd81920332266cc350ee9130e61a8778893f30d43d1447198661de20fcca6d03f111ae5368c1e88b727c40fc442196d6108220fcb6b181d103e2078b4087c7103c5a1400b881e002a038c07116810f160388b42872701c4005435d88b61fea19fc45b0ff90c7622d8b3e842f107c3fb4157883e219205cc1570fed012e0a582168027004c025402d817200b2046c0550119081e0608206813f027c46f428195ba0f8a00bc01711b907c60f88280862f02e42b1430b8f92138a14ec54b07250a3644e872e83d707ac3c8428b846e133205ec2d50b39028e05e80a284f71d3c235422f8d961d1a075c0eb078903ee07d86cc844f041c1ae4217942a146c2c541dd952632d20aac3f511c905063a98ade81e721ec079413398ce0ffa079c28b07fd02de36880b68137026c46f40c982ae219205bc44b0cd101ae053837a80b723845a487990161008e2b28a0b16ee008a018c639006101163d088e6803b08740228217003a050417088e507da13b443c88870e922664124805b05a21ad45d484af00f601f43a187b309020754524806b030a2f043358257158e267a035c48111c214b428b86c305b2239c5798915164a1e7c14683c880b701140aa84ed003a050447283ed110e266442386c5062e0774039807f0902182455f866b030a238428b87410c721eac4bd8b46808b2dd42778ae7156a01c400584ed11ca007418e80c9168621ec1178bfd0fd61d2410b8a3f14ea05544fe814105c2221444089990e9e1d34124807314c2326c27d8481167e1e0463389f103f204cc472874300f601f4486891b0792275c05b81db07da28fc05f82d1072e252c46189890fc201ac01c805b1522127c4708227060e0114079413398221ca43628c1d067e30cc57d87a310b2301459a8d1d09de2b9c2768885110232343a48c630e9e1d3460887290d8a306419f8c5115f6325466f8779026631bc09788d315de09ea117c8e502820b843a1873111cd085e36481551a3a13bc5738ab500e2002c27688e507da007418e80c9168621ec4fe814105c22dd44428887110232343a48c630e9e1d3459a898318ce1164039807700f6298453a8c9b03e6080427d8481045e2ff46088c0f13e2301419f872903f21d5c60c8afb192a1e8c62881330ef204bc63785b311a623f45748b1108ce1db466f827b19ce276c68181dd11de12c455f866b030a23845a487990aad05560a082e111ca1d7c2768141003a23940aa83ed0bb224c2102ccb30229055617082ff0e8500760a088e509da21e44428887110226643a7874d0492237c0aa867f05ea0fb446f82e10ebe214422782950d7e2384272813d0e8601cc03f83c915aa098406588df10a2113c14a86bf11c2076c102866b15460664238801d0616239a102c48115aa071c428844f0436239c2a686c5105e20d441887ab14920a720aac8df110a22043a7874d0d8a0cfa0a0c8e50e921d344cc8881110e221443c84ed09de2a4c0a082050e9e1ab419f88df15f62dd410b8ae7063a1e1c4fe863f15a2303c4708b49156a01c45a18b5716f61084536800b10f611640fc8a3f14ea32340aa874d110222142768a93040a1d3c356833f11be239405f82db11ce1cc41f080a30e8505565fe8c050eae1e8c48c807309f6298468e8b4911c22dd46318bfd0f5610bc1d787050ef2337c63788d3166a130c5778799090225b421e84d302aa09ea051c0a30fe108160a08a9309da21e444389990e9a238447284f101960b6c1f681990cee237c38484810a3a08141f0818d154514762f188e689e323941f684f111ce178c0b288de89e31b240fb80730f5610bc38284c389022604269418d8f5610bc0c64141952613b44438999028223940b284f0828304f454982db11ca0fb42768885110e22044cc874f0e9a1c24356833f11be02fc493866b00f612043038097121a05043a18a870cfa05643d5818c853b120436d829d0d620b6426186630f350a76376829c89fb120455f44f1819604f416d83ed11be0654493866b00f60dc42408607012e)) (q (ReplayFast.packedGroup 6 0x114c3b242a997fa318c27c8c0508e2152408d845d0ee104c61a7845482572c345878131024e04ac15447c3873a0caa196c847089e0a5433b832c89ab23b4433439b8086081450b43319796345442e88cb15d62bbc673874719fa0cc2003c66d000d002e67384d50015081610288e0833b0e6c0ce42dd86ba2e4a0cec19d05b91b4e15386d2834f069c10b47a39a3a21723cec66d0cf223d23cdcbc911b51a1e36286868f0f22743e38b5b02ed1b0631b86c088e31ca423842ab8e520b12154c2a9055623ca237caef0f0d0d0e23783428f23180c3c7c8cb11521dc622987708edf0f443b7478b919622a43b341a793ca069a05cc0b913ca03323b1c8ed0ec51d5e67387470e5a283c1e887568f0f06943b8477f869e10941a6c34d0efb1cbc2c6477b99ce1cb23bccc110e5222f21a1c34305b102865fe80a08eeb11746358aef08361dc64748b1107a22f2c3b7c4551a2a1d4a3b6c1a50ecf2bbc588876591d22f2c3b1c3d11a2a1d5e212875390ba0d3a1a5c76319060d2a3a3c76d11d51ce63b68d028e5f2b3c475472d959e340a234cc71190d117663788d0883731bc6434393872621fa207c39310f50f466a488f0870f3524431434f9a922182005c469081e2ad458181c30ece2cf43c08c671772251c6378c8516222b3c6808b531726301460c8c5118ae31ac6408ae919ce33f468b875b186e002c43d87f308b617dc4628aef11da0d341c3834f1ae50e1e20d845d07ea2392143c93f050d09d60aa827482a7257c1c3404b82a6012a009c01500250236489808c83430f440d047239596238a38fc07711c918fe05c863e8e2715443be46298c52237a1a1c34311b903e617180f8884f0c74213435d863a0d72266c4cd0d550c7610b831c815f02bc46e434585c60e241a2470f908e21a218fcd1510ba339c1a681c9063d1c1e1b788ff1261194e3298312819b033458b47038bee232a27ccbfd09f11bee4f589cc8a4f238445f852714a5111e47088bf0a4e265422346dd8d461c7a050cc050142315a325c64b18b11b5609c82e9176d1b460a280a289db23845a4879909d9192e57d806d06422d7c5b0822717ee192c526461b8e06186a35dc00511cd09be47181bf122a09bc1364609824a1e64304456987c20a2a1a2c36d146d0b4e2dd86ba8343068416941d385c60f4c0e983450ad11b36005887b166a103a365c9b70c65023e180808e810b2ff4608872901091ae6335821a89f3301405044e188a2113c270447789f22392210c7210d321c62044c157160611dc3c98421011119ce60384eb174516f61508672890b077c242411b98c616f2089c113023a046a0e8c6a10959046e08d81d08b7b23f421a8c6e8987318c46888c518de180c6268646886b11c421a84c286ab1ae41aa85bc8d7708c42f340d39696304463184ef187e30140698c19098631bc47e46b796be2d84113864b148d1ad624c8bc305b116f62de85c2806b00d430846ab98222704340465b87da196a143c2870e25005e00b82ce8a030ba428045e1980e30642f046838e522c1a30dc23305aa296219ac1d3068a0cd2206c61b081903b60768318844f2d841138b5e8d031ca44a3447788ee085a33ecbfd11b61dec26145618ac22ba233ac8e3189e180c5e24673979204ba338c66b17ad19a61c482f50cbd0f061e083ac8cbf03042b1465b85ca196a32ec8b31181172644e87490edd13e60fb85c889ef13e427b83388ca31ecc13645e786ae107a041c08311c9149e47088bf0a4d168e41e858289df2d2c2d14421863a279462240c994ea02e427d8bbd0192147410c89fd11ba2b9418e8608845308643cc812484333114210408996a6193a013c8e711c60edc1bc81c5057a179c32881ed011208a42778027043110660ff84188cb708f41db8af68ca7071c0e281fc8a07140c1ee460198a2130a2cfc7a90e461c02073c8e30e92167a070c0e701c21842210cb4b16a618042104651838a0edc5ce44cd93821332327cb930046107a2f7cb4b0bde2382323cc050c3d150e42385428c7f13ec18e45a3988a168a318c7a7163d01ae1e9806a8c53029c1cb810c8c430bc4564461f88d612fa2f7cb35136217ba2e4c8e504661722304cb4b16a6238409284210046180659a8c3e8be7120c13245ef883e008c5c945ed95ca02e459a8b3c8bcf238c0e283b704d9176636e86fa84cb238c0e283b704c9154e2758c56835b08ac0d682d889c72be446f84e30f26154a2e3c4e30b5116ce35b801d112916a657c88df14ea298427d87930ac9169e3948bf6899b251c53d84cc8b472d4c20f4241848223922cfc60111c5167646e88390b6d139607789dd0792091417a800100fa29f20a1ca6b11c503f647f85e281df03bc07e8103077a0edc30f84e4811f00340a1808e8b33130432945979792008c190458b8f660af434545678ace0572135c4a104d5132e00088e50792132c0a28742899723944ee824502c2132a2c2c3b714f915fe27d833e8ad30e24024456594ea1f942a9456386e60ff22b0cc630b65157e1e489288a930b1421a849e855b085c1568ae689c72be427144bf928e133421ac9431831043e472810e870f238c240889d086e10bc2cd436b885e1392087c10f11ba15321afc8e30e9e0d7a187c29508d9043e087897111c50c3621a8508821f252408782ef0e85043e41c83f11272) (ReplayFast.packedGroup 6 0x90c66f8a5d191a23745738cf5141227f445c85c1001506e623d8129033229c40c440d982ba19ac3aa8aa28053044446f81e50052041c36288e10bbe22d44238204805300a406c88e68053238431b85df07da091447382e5051613141e488e3077a12043d5801d14d61bbc1ee8ab70cd6025c46e8029058602fc3a18aa30372076c0cc82b30a210796473833111c60ec206cc8e1116e18dc2ef83ed09260b2c33686790c562a7c1d988d70d8e12ac22580d900ee0624131866b0a8a07921d9c3ed0516131447183bd09021eac28b827b15410ec61f6828a86631b1447084810f560cc442788ab0fa60ec4217870509a50ec6427801d18e50cc647388e1113a177c00e8a5d05ca1eac088872918222dd45fe8a6102ae237c57d81a7078a103c3f588bd00b6319c5dc82c507da318c1458c4d156e2cd40428cdf167a16fc60284f90236315c635858d19ea34741218c8d00522c441988a090b81091e46f8a6102ae2bec0d38b351679065e59a8356806b02fc01a419198c6180c1234111843a044446e82431245044647288e70762248c44e801d02221eac24083ed07660dbc06581ff0a9606440cb830487670e741f68481078208bc2da878711be12ac1d943c1913a0074240865b12ea1864349889d0eee01ac46f816510122d6c2d943b3831a249a1d8c8e5048a0fb408888e7079a0ec431089050e850ec60888923003a239c3d589f3156e077c407824d00fa0a0214fc09708f9044635d89230222237425789768223248c14f88e1109e239c47283ed113a00745aa87d50f560a2c24781fb076204443a143b19012237a1bec6950b910a7e491801d13e622744708b5503be0f2444e801d11c21eac24088e5048a0fb452a84af12e201ec03e890d075a292412e822b156e186447389b700de0a7c1d985110806077c05f8193033a28121b4c0cb06de0d4c2a543518a5e19dc36542cd96a605b20cbc1ff047a0fa4166890f0196065c0ff823d07d20ec41b4837d11e60afc0c7835087630ec41e042698cce10ec2a88839146609a423a8bb5022d13063338a490d66130416c49318d8a2c72497c2f30e85248e472892292530b6423d850892470fb4471823d11c6239c1db8496923712bc52449198476028c3a14915908a26ea454c6031151244e30188ca8b8f13ec53a8a61167a02e42e3490f85fe0c043a1436198d611a44d783608d230b2435686908e1f20e4387438f94c229d429e82a083430e3c0d04909836623142d6ccdf11ce163452685ac9177301c2f088ba920f163442948fd84de1d0a47dc8e30e4609cc46942cb85962382050c0a10f2123c611d874290a7337c42988e68ec31eac226876112f51d560cc87548bab13d42ea44e989ea13a2330c9490e85175622285d48a1f2b9453084fb06ba23745c9850f16ea0cfc3308b4a91df2384053819507960182461c43b135521860aa8860899b133446148eb85a2234e15e8c2290f325ec16c4361979634544de83608407239403e8202890b31ac1984011890a004443d46bf91be214422786bf1526237c4288878890b0b44398848491a301c4207447d8f5611f427988d4918730140d28c1916223144623876c914b10d43bac46f11f61dd2133c1c709061d8413345a3989e219207cc2e301f203744ac81eb0e85163e2c785a311e90b5e0b282d6912f225c45245f1909218545da8658883b17c420e48c18e5e19965e5831e8b6b08bc37240af8aa219942da80ae81b7298406d486995f2237c5308ae7038615fa3b7ca6114ea21a23b6c8cb15d62bbc3b7453d94c214f22d6c9470ed915c646f85510cb22ed451a85290ae216b2442c2a7110907660b281d9059122ee238888e8c9301ec03e887a8aff30fc533857e81b729d427d80da850b0a1432448b998c6315c6358aeb137a0a9c40b883f024e1a0a458c5e118ad223e631811b08ba1d9a443c4af0eb91b4e6318c1110ae1b4c2ab476f99ce1dba442c817024d21fe3ab878d10a51d5e63184c3107e2bbc4de8756869b2c4466f88cb15d6114c1a6487b8e620a0243ccc7304f61f5c26f487391be23840e7861505291f764738cdf0b1a1f722bfca610afd186e68a861a90d313ec21e467f916219fa433c4f910cb315c41e476f8e721bf63a3876e88f3237c42884790df91a0e6088682835f06bc46f484b89e62f3a3adc3871a221d6a151c74705450e9666f88e719ea1634425434d99be239c6738739141e21741a7834d0749218e57589bd054e30b441f450d91be14bc42a844f0cee1432430cc8d0ecd214e4658aeb15de1d5a425c79111c520f6301878a855b055c15647db989e238c3bc87da906722dc46043e387c62a6a3edc6ab0bee11ba372c2950fb5186e39786e4806b047401a419b817e066c2d5861a806b066c01a481387e2178a404c39d02ca0ee2237cc630c0611ba401c8b70a2622223b2ccf511ce337c2c687648df71eec37d47fd913a177c45a85b28557270415547fb98222ff45dc84f90f891fde68e82a88fcb04fc2ef83e48fbb339c68a81c9070e1d6e3ad834f07491f3646e8667015d1f261f883f512f91cce13d832a8c831ccc3208a4c801322bc004475399ce109439c8a0f0ea502d6356897d10b6214405a808a867724b4350833a8f8b3014261811b0ecd1dfe0e288e68ee3339c39c8a0f10ba1dfa237c8c508dd115663588a913f6))))) (q (q (q (ReplayFast.packedGroup 6 0x13ec12184b911c6313c2df86030c8e13e40d28c57162212a663589068833237c64688e511ce01dc1848d1d00f6018a1c8ccf50b1a23a43ee430996ea337c00588e7166a0a82177c8df11ca239c005830911be239447383911a3a0dbc20c82ef05da1d0a1c8cb7511ca01dc0058cdf191a239c59a82a08613237407d8497090a090c68e88e30722020c33084af14660bbc23a8307176a13040148501061214e224bc07711c9121657288dd16ea2ff4530815711be2bec0d383c5081e1fac02d8c6708b623843cc8b4914ea13ec121831d11c6313c2df85f70c8e3014646860318c6069458884fb15f6237c5ba858d10a631ac59a8c57071e1e6a23fc8e3189a12043d5897b12110a86530815711be2bec0d383c500b6319c4fe853d188a16fc5fe840f0fd6116c602846b0a92130c57784fb14ea23843cc8b49071e2f241d7811b16221dc4036c4fb11c21e645a48c6317fa29845d1856104862b9c036420791ca08ec3a1419d87e60a02059c11100f601f446f823307a60a0411a80b305662f044ea891101020e0c53f411397922cd41504063840e204a02ec8df032a017416886d507a6077c053840b033a018c089447d91ca09ec47888e2847308e454a440398fe238a200c91d11c90fbe0668c4516ea107c42c819715c90f0617c88e4873f12040c6831a832f27f40cb435195d6270c48a426b829e068a111c23304d5068e2ef835082d3065432b414d88f613cc4da410791c2177c23d84f3090e18e44d184a70532292a04eca2302d1002e04e88cd001503be42386b4813b002c077810711ca239c0a688e70ab221b4473836f07de032c175888111c61eac04e836314f21d7a0a6c39f11b9041e0d1800b110621b4111800b07de03bc47288e7020e08f41e68ae3120a0bc43a141078346041c00583ef10da220c07788e500ee239c2c684fb14ea323468e822711022dd45fe8a6102ae238c6268975095e12041218cdf0d2618645738217063a0f143c0840f0fe6319c22d85f7029a0f04493414d91be2be44f4816510b2147c602839d0bba1fa42358c6309862d2c02c8aef0642236c08d8401048a0532200c12f162230442b0872f0e52339c39c8a0f0522344459a855711ed088e46e86670876146c41c82230c19070640f82108347239447381c111ba068c077839f896a25c447141c1834603bc0058883110221b4473855906de032c47189750d2a1eac24084af0d620e7c46a809703810ec646e88390cce264416e428b88fe0e7a127c4130e1d068e00588e501de220c44083ef11ce09141e681a311be21441278ae3120a0bc43a1424f91c625d425787ab0d260e7c200889f052a06de36b86f30b29068e12283cd076201f403d8af0831323744708637092618ac41c854082d306dc0d182d882870a2c0a140ef81de237400583ef0486238c473828a81df239c00588e511c221d44418189017e030c06288df049e19dc4c789a30d8a237c005888107de0a2c24b88e312ea0e7c07787ab0d2a1c2416c8529086e110c2d287ff02d10626473818886fb1204239837c873f238c4ba84810f561a5443c418980160fbc436888310ea22041cf828b11c625d424087ab0d2a12bc4bd83c105b206240cc8980873f23844d181990acd0dde23d884a85bb10ec333811712510afe5e483f70641099e58282671465044615f818f06ed034e2f385bb07ee2b9c16e400b91ca1aec00540cf98ae0eca005c0cf073e0444005848502a6034a1cfc8dd11ce196c4b888e282a70e74362816508be1a8c28f40d381a6091406783cb07da11f434488e681a7318c0888c110e522dd45fe8a6102ae033c03b84fb14ea002c24289e9019a0f1420787eb117a089c1f68d1d09fe100c57388e719be2d2c28e82310b1a0a2c0a98c6709de238c6268b3515f22ee427c86ab0bee1dbc069845d191a274c2b08453073e136a242c2450016033c1e583ed090a11f434488e6890b21440b288e70516131407788e3077a31b45ad84810f56007437884a912f62b12224c7bb089e11244d3814f110d11f612283cb09220ef406582f507da238c24087ab003a239c182836f14f21d7c1b1440390a2100c473442f91c2122c31c889a882f262c16440e791c61eac07340cf8016239c47080cf07da0a2c26283bd10a2238c24080d991c61eac13d8416819f0444005842f11ce0bac27288e107da01dc09682450cee035c2ef83890d8a0a2c1e484c511c60ef406c885102ca033c24087ab003a2abc13d849915020b243458bf918e6202c379890103c2190c28485f90a2110be47083ed10a2239c201c1650516131447180ef04f631b2005c00b11be239c0a943c18cd6238c24087ab003a22740c6859a82a70fb432d88e309021eac00e824311ba249c33581530a11006e39084990d62006a1d9c8a91622318c30184848763238c24087ab003a2274121822b11ba1ac46548926866310dc2ea402991c2177c45a8cb31435002e47088df0052033c470802907da002c198839d15fa213c40c86c68663238c14588e6819f239c27283b3019e098c0f24205820e1b1447085df116a211c1024263902601ec10341b989e606e20f2c8dd01f62af2005cc630052239c175811116ea237c530815715f6069c1f6807714ea13ec29e84b90b7e13e447085df0f322d243948c1117fa0e2414584c511c631341de8b35003a) (q (ReplayFast.packedGroup 6 0x17c2085c8e711c2009447286770016177c0748cf5151218f405d80bf00ee00a405680590a9a3474051847d16ea2ff4530815709f629d405c83c5081e1fac02d8c6708b6077c3cc8b4902ca064c1688cdf191a08c418e85bf180a11ac2a484c315de020446d8bc9166a15fa028c05103a10206297858d0bbe318c66f8c8d11ca046c21a8b110e5e0f44212834f10ba34543968ce7174622742e08bf310a609243a68a9318d61f3c14182950a2a315c1948325079e025c626831902220dd404040e991ce0094472854d01d217d457340e991ce009400588e511c2153468e80770b1a2dd45fe8a6102ae13ec53a80b9078a103c3f5805b18ce116c3cc8b4919be3234118831d0b7e301423585490f8a236c5e48b350afd010668e8bfd14c2055c1e2840f0fd6016c633845b1692238429e8c450b7e301423585490f8a236c41685f515cd0096012891d11c900be67a8cdf074a1e343c7402595f629840178ae50386237441c866701f62dd45fe815711be069c1e2840f0fd6059c3948c11117a1b1401281950082337c64688e500160e743dd80b70486079428988e3189e0684351868d0bee0f8c3478c67010a244c57780e911be29840ab8afb034e2dd42f740e989f2315c4548b1101c61d9468e80d707ae12bc27083770a0a20541a140e381f6237405b8513073a079435186c50d1a1eec41c843b0cce22cc4238043137e1b7c16e854104421fb2017cb7517fa29840ab88df15f6069c1e2840f0fd6059c3948c11117a00940208cdf191a2394473800b13fa01dc4938a750a7a2cd4257807d00f613ec1f78983180a13e4633846b0a9211c413388df017e06541dd802f08a2238c053894f0c22042c07180e906460c62133c1d300c634720e9ccf50b1a06e60dc84fb11be27f45fe8a610f1a2c04121878b16962b9c32541b98b46238a0b3c02502ce02ce46e88e7048602cc471416791be009402088e511ce002c493807b00fa12bc1cb89190502253c471800103ae1f9c1cf402f89021974117818d16b5009602088df15f6239400588e10bbe20cc4718c4f0372002c02088e1116e177c01588df02ce237407d8667087620e41ce8493176a009468e80e501ae06245288a2d111222644bf87cd076223242ff87a9153e18ac2e8802e8373044c0d0c0fb11ba1b1447188b7073a124c3dd80b703ca144c3518a5104661e0c31183bd053219441334113991a337c5ba8bfd14c2055c0d383c5081e1fac02d8c6708b617dc042891315de23843cc8b4911ca239c00580bf00ee29d429e84fb0f7612e42df84f918ae22a458881130d8a23842ef80290372211c50b411399ea1d942c688e9179634743ee8915166a16f2012c8e5001623842ef80411066238c119816701f60e745da88dd1072199c57d88df19be239c2c6823b022633d401484af00fa01ec3a18377129e14e404b897f0ab6104c28986a714ae29440e382d9077a0092089ca6115ca070c5ba8bfd02ae069c1e2840f0fd6016c633845b189e17dc47188e10f322d24646800b092e29d427d84b90b7e3014323883d18ae044c46d416791be002c47085df008220cc47288e31232239a020c8e5123a0102068c72917fa30445dc82c511ca0fc468e815518c6323404c8a2f11c6313c30184cd0b19026667a858d0551023627d8b7517fa29840ab88df15f6069c1e2840f0fd6016c633845b1692238447283f11a3a05546318c8d14ea14f425c85bf180a11ac2a4808d11c6313c3018647034a2c44048853f15ce20b41d78c5718d61db42c6409199ea1634237408d91c2177c5a488e507e234740aa8c63191a2dd45fe8243145e2b9c67a882d0b1a0ebc33e87748083237c47288e70832017446e8099151a01f403d89710f42238c3628065108e08cc46f807d00f61e8406b819516360f4c0e983d709c20fcc02087430122023204cc0d10832017446e8ae5191a23944738b75013201dc53a409999be090c471860318c62ff4530815711be2bec0d383c5081e1fac3948c11117a313c2fb88c515de13ec3628d1d0386002c25c878118ce02140d28b110eca211c257828f10b213e462b84a8811b0b3c2508051050d019647188df0342035c0ca808d16360e2405383d307ae010450489f71282059c04c82b900ca2a3a147c66706ee17345bb801b168d034620c805d11ce237412188e30167237c0ca88e5014e0e5c103828f05d2034449681d080bb237c530815715f6069c1e288e511ce002c05f89fd00ee249c0c98a750a7a2cd40c7807b09f612e40cb83ef130608a402e8d1d00c5017666f88e500fa02cc46f88e5017e0172059cc8d17fa301423584f902362c442388b7514c2055c46f8afb034e0f1420787eb08b6152427d88e5166a27f405f8c630b1a02cc4718c4d0486315c5738c6b08ae04bc43f441998c62dd45fe8a6102ae237c57d81a7078a103c3f58cdf191a2394473800b11c2016c2ef8c6708b60bbc60887290d8a2ee4162841911ba2b94333843b1072070c26280d700ee29d427d80b7048612e44718c4f0b7e180c32384f9098606945d18aef1622339c39c83910052211c0dc849915022d1c35284f5139612bc25a44c595f6298420c8ae5038623741778b7502ae237c0d38c8d11ca239c0058d1d00ee12aa25ac475098d12ae3948bfd14c2055c1e2840f0fd6016c633845b18222ee41628c6314ea) (ReplayFast.packedGroup 6 0x18cc5b7848d0dca327435284210f6e298c540806705b20ce45148225000d00de4708677006d00ce18e8b52804b05941ce84810f5622743a4888b111213445ad81d90d261dcc2e4401f803e00cc362802511ca01dc0a9844880a31b141ce845f0d46079200fc025003e23742a887cd0b7200ac21d80330d8a20e42cf871311920e043948c1116ea2ff45308157065e0f1420787eb117a199c4b085c30b3a2b940288c6310a2337c64688e709f6113c1218c4f0e3e17dc53a88c5063a2bbc3c08c67010a069458881030d6a12bc1bb410399be32340058cf517960e445d184f9166a143a057c8dd0e26232421d86c51072167c05785510f9a16e42a2802b11c2177c29a85af111a226c0d488e111ba199c4b088510d8a113c0f28677070a08fc38c401f91ca007c02888e706de032c01280331736040c08583f30e85042e227816501961b1447184810f5622740b086e1095e01f43af874312f6102c56a81c7156e0d7c549851f052a11b414f80ee820700cc53088e711ca014400f8263055a01dc2d48af90a7a032c5cd8a75004a3234005808307e61d0a04dc6c50ffa201c1ac408399ea1ca46088bfd14c2055c15683c5081e1e043f988bd16ea319c5dc82c515f213ec6318cdf11c6313406c8243010a2d2c573845d16a62bbc0b68c0509f2046c62b8b1118d62f2c1c8856115d604bc63b8c79102e2364190401f80a2318c01987291822009466f8c8d11ce2dd40058bfd14c2055c4708b4901061e6433b83930fd622f408182ad078a016c6338bb9058a036430188c515de007c03b88e4803f16a400f85bf15ce301427c824302362e8c5888ce70e720e4200fccdf0e5230445ba8bfd169229840ab88e10f320e4c3f588bd055a0f1402d8c6717720b1463180d90c06231457788510fae2be41718cf50bbe059427d8a750b5216fc60284f902362c445e583911746158444e827b152604bc0ec82c913fe126c40081e10d32026c505843114de007c35040d990a2238c240889d01b1040e47388e500f6018a041c8e10cee00da028c02502ca13ec019872918222dd45fe8a6102ae002c2fa8ae7042e0f1420787eb117a237468e8c63191a2394473858d010601dc53a831d0f02319c5dc82c500a2180c0818cf500922be40878c0509f2046c21a8b1110a631ac62b8c59189e04bc0b0810b13d2147c190827b1695040e0198a61004a002c2fa8ae709f6239403b8a75177a239c2c68cdf0205043e573831d11ba2144362885913f20fdc5898b93029e068c104410b91ce08cc1e98c55089e0594362816116b612bc3a18761046a076c159828301de2f0402c84f306ee1bc43dc85f9052a2d8a024c11107a6315405f819300fa01ec3a1894f046a076c15989d518ea0e0c1a0804880a32dd45308033004a002c2fa8ae709f6239446e808300ee29d45de88e70b1a113c0b288510d8a337c64688e309021eac44e86e1020633d402889270d72042a028ca6102ae17d45738217078a13ec18e878118ce313404288e3113a12043948c1117fa103c3f588bd17720b1446e8d1d18c6214466f8af901b22d2c5a9816d180a13e408d8c57162231ac3ab885300a204ba085c7ab124e19ac257893b14921ad2081c72918222dd45fe81570bea2b9c10b83c5081e1fac45e831d0f02319c5dc82c511ba347464687fb166a034a041c8e70b1a00cc3948c1116ea2ff45308157004a002c2fa8ae7042e0f1420787eb117a347466f8c8d11c2016c33b8c6717720b1401b8cf50ff616fc59a8b3c806f23842ef844f10a21b1401582050a762a2409484410d6a1d043df84cf086e11942e2872a806700dc46e86670066009407d855112c2040c1ce8bb501060ec2081c037004a17d446e403791ce0094019803702063154103410382ca0e7447184810f5622743a48aa10206147c257828a81d31634432403791c200940198677001600ac47085df073a059420e82cb176a0b2440188c907b2214422787bb0db900ce01288e7006e00cc46e810f10a21b1432c4033804a00dc07488e504662374470829d0cce0b442a88961021607fc04182b700660b02085c5f511b900ce01983b081d300dc46e824311c500de4738025006e020647282d103be059462a820711c612043d5889d0dc212bc03e807b0e862924205894f153a00040fd8bc100b2071c3f786db104e147c5604051910a0c8201bc00b11ce009447288e10a9a34740ef86770bbe00dc16884fb02ca014467a8615015a212401480590ae22b9c03b8b3516ea2ff45308157055a0f1420787eb00b6319c22d85a90b7e3014235854914ea1634470879916922be46318cdf191a020406d8135179210f41d7867d18b2046c6358b110eae26e44294081991a337c5ba8a6102ae0ab41e2805b18ce2cf42df8bfd081e1fac22d8c0508d615242618aef0b1a23843cc8b4915f229d406d8bc9075e046c0408b1113ce1cbc21e83d10ac21d4a028c8e7004a002c4708677006e010647288e10a9a059468e858d16ea2ff45308157055a0f1420787eb00b6319c22d85df15f2318c66f8c8d095e01dc2d480410b7e282c4f389e9180a25942358549118a21441c587d710e211fc2d682970466313c52a889d152627d201bc8e511ce02fc074819500fa01ec16883970146029c54e894f006e0142074c8e111ca0094473854d01d233d40858ae7053a))) (q (q (ReplayFast.packedGroup 6 0x239404e88e7007a01dc68e8484807b002c01e88e511c6239c063403d807a01dc472403d91be02fc47388e311ca043c085823b0016256c0bc8743043e00f2087cb7511be29840ab8afb034e0f1402d8c6717fa313c27d853d14ea12e42df8647180a239c64688e1081e1fac22d85f70f322d2466f809d1a3a238c014858d19ea20f462b83af17922cd4050410b91c6180c08588e7191a313c5ba8bfd14c2055c46f8afb034e0f1420787eb00b6319c22d85f709f614f453a84b90b7e191c04e8d1d180a23843cc8b49166a02845e488db18ae22a4588839d11ca27f42578a490b1a214c42288f10ede0b845738bb505b9042e472807716ea337c473809d1a3a2cd464682a0818f08ec068409d813a002c0a2814711c6080c473409d813a2392058cc630c06069204ec0b111ce238c005809d018e04e433040c783fe01dc005813f11c222dc2498677018e226c2a6863b0c6a237421d86671072141c2c885fd0b9e28cc16087c10f7a1ed43d88ba90b1e0904516409d91c6239c005809d0272198204ec4af07e207fc46f80b111c222dc1ce800b027e027447383f103fe238c005897900f2198204ec8dd01f610ec3338839176a06244ad809c81630b4447188e703fe0fc43308137095e0b84058854d04d22372058cc8d19be238c3018c63189e08745ba8bfd14c2055c00588e707e2198459a88d10fd604e4470879900e22d240588c6708b617dc4628aef03fe0b4409b84af00ee01e41708a7511be02841838979179223742878a33180a191c2c6847511b606945da8ba316221304673874700521ce43ee40d1926a27144f740b394c229d427d833e81432bec46f84fb071d02661e98151050502464fe84f08107318c33a400b8d76002a040c8c508a900b620a89f9005901965888467194e1d8c0aa86fc80c72984032405786fa0b62017ca61177a12aa00fc7ab06f9002e017801f0fa61f4402b8063003e00bc404800a80c723743338961107210ec36288510e120ddc00d810b0b01002e4738081003e315436287d10fa600bc472800b15ce199c21d8551107217d4025870904860cac2cc801b11c60b7c3d98a31046623fc5d4400b91ca01dc02b872918222dd45fe8a6102ae085c1e2840f0fd622f447380810016007c3e38c55005e33d466f89a1191a239453a8bbd0aca05943c083b918ce0b7c5dc80830b1a32344728b7513fa065c031841f0fed020e0488d1d01060fcc3a140918e5230445fe8a6102ae085c1e2840f0fd622f45de85650f02319c5dc82c509f60264048827b0205020602b802f003e017647085df0d8a21444d0802b02ca19fc33b83b900ba1774246852310ee18b41c28a8115c21edc2d7883103fa09444db84370b8a1752032c4fb01a5015e00f802f1012007c3e3802f11ce015c14d80810bea237202bc01f005e015c46e86670876154441c80650b0502464718c4f128e0242032c8e111ca0b440b28677048601741dc88e30b2611d411982c10a4a2ea40ff865880bb23842ef81650772177424688770c4d015e472801f11ce23842ef802f02ca19dc1dc82df04f6177424688e310ee189c11d80ab15ba1fc43a1402f803e015c01787c311b900be46f805d032a015c473800b003e16345ba8bfd14c2055c57d81a7078a103c3f580b318221ca445e8c8d11ca02fc4fe8aa3166a260c59e8c6717720b145fe8c1117721f443e987c713422dd4530839d0e121f0c1dc8ae70d8e070c40c85e71a3a301427c8435005e315c0878c4e80bb2dd4530815711be2bec0d383c500b6319c059800b00ae23845808c4f010a2ff420787eb18221ca445e85f711c6239c00f87c70b1a33d466f89a1191a23943e181a115ce27f408981c307e2311468e85bf0141015e00f800b19be02cc3e389a116ea2ff4530815711be2bec0d383c5081e1fac6088729117a1f5464688e511ce13ec06880650016007c3e388df01a2029c47387d507a6265c0ca8cdf13422dd45fe8a6102ae2bec0d383c5081e1fac0598c110e5222f464688e500ba02fc4fe83f107be0f9c5518b351a3a062c4c18b3d18ce2ee404c85e7038614f457382d500ae090c201406591ba2b9412188e3189e17dc03283f11a3a02440428c67166a260a032cb7517fa29840ab88df15f6069c1e2840f0fd6304439488bd189e17dc471800b0e3e29d418e878118ce02140488d1d00ca2a32068c00b003e1f4c3e8870919be02cc36287c713422dd45fe8a6102ae237c57d81a7078a103c3f58c110e5222f464688e700b6319c5dc82c502222dd4530815711be2bec0d383c500b6319c00588e10bbe337c5fe840f0fd602cc6088729117a239c09480d1153216fa094c01f11ce237c05187d5191a239403b83091a3a1c1c40c82df0d8e0ee2088c8dd03ca199c21d8839048611d41bb8bcf11c6313c27a80850122347440c880d04220b6400d810b84be2a02059c8e5123a007c47388df11ca1f4c085839d07721f4438481290166249c48c81108253002c47388df11ca007c085839d0fa21f544708b0111c608ec09488df0016239c472810b11c22c0448c88e28253237441c841312fe025c29c87428223238c087c4810319042e46f801f11ca1f1c3ea87e1123a0bba00fc8e5123a007a081cb4b14c2085c53a8bbd063a0b32003c44f0d8a25ac428802b0bbe22d433b852f0cfe224439584f71132) (ReplayFast.packedGroup 6 0x29441c888990776111c10289bf09ba19e4514801a807b2c4448388e6805f01dc471860318c6313c00b872918222dd45fe8a6102ae00bc5738217078a103c3f588bd0bee231427d8a75177a12e43c08c67010a069466f845311ce00f446e8b3500c613e462b8191191a2e8c6738739141e1df41c38425069e1e8c00b8b75005e2374627872918222ff4530815715ce085c1e2840f0fd622f42fb84fb14ea2ef425c878118ce021401e804b001604ec47388e300fa0672025c8e30c06318c46281a519be114c4738c4f16ea16fc01b84f919ea315c2c6819101022f2c68e8391191a2e8a01ec8e30c06318c00b8c4f16ea29840ab802f15ce085c1e284fb14ea2ef425c878118ce02140d2872918222ff420787eb117a17dc46288dd11be2bec4fe885909f2315c0c88467191a2e8c01c812f010633a439c88e719be283c47b877d070e1094259834e8073237446f89fd15f613ec53a8ae716ea298459a8456805f01dc005802f027604e401c85f511fe199c21d88390aa21b14025803d026e28c4257801a807b1b1441c843b0e021c9c16e403991ce238c3018c63002e313c5ba8a6102ae002c0178b3500e229d427d88df0172260c6338085034a1ca46088bfd11a21fac45e85f715f61e4c01e8ae506ba193c27c8c57032231ac09c8c8d0072239c3a183f2807b238c3018c63002e313c5ba8a6102ae002c0178b3500e229d427d88df0172260c6338085034a1ca46088bfd11a21fac45e85f715f61e4c59e89fd0bce13e462b819118d604ec09c88e7191a00e447380fc80733474483402f807a00bc00b805d015d00be38f803d15ca2984471860318c6005c6278b7502ae085c1e2805b18ce02140d2872918222ff45a488e10f320e4c3f588bd0bee231453a863f191a16fc58884f908ce2e8c4738cdf005e339c68e8739141e2cd40508bc9025e020c47b80390b19017e00b843b10721b143808727040a0b72023c487029900f638f88e30c06318c62780170e5230445ba8bfd169229840ab88e10f320e4c3f588bd0bee231401e8c8d19be2bbc47385f50b7629d427d8037019a33d41e2805b18ce02140d28b1117960e445d184f90b7e2cd459e403d96ea237c57d803d1a3a239c6468077002e29840ab81a70a7a12aa01ec07711c6180c6318017189e2dd4530815711be2bec0d383c500b6319c04281a5191a2c443948c1117fa2d24470879907261fac45e85f7118a119c473843b0d8a20e42cf802b13fa002c09f853d188a16fc27c8ba3166a02845e4812f010633a439c8a0f19be0e4447b8205116a211c01c8d091a1609543fc879d022a0e1420289ea80731d1c3ad4017802e00f446e84af12ed005e00b81830015005e0058039027a011c01e889d027e1d244f088a7115e00ac00b84810f5605941ce805f001600e447388e5027223c202fc10912ea161c349851f08e61ac421b8443097a198c26483c2808f00f43d5805f001600f400b8039027e04ec09c88e511ce011c0b283d305a2080444e87ab095e01f43a18a9d0816253c0008a2100b229540e3870b104e2b1c37f405f895e2922023c8e505a204ec09c820104662ea412b8bc103aa1d0a01cc039007a12043d584af12f500e6470800b007200f45808047002e124c33b814901cd011e005803d11c200e44738b01028a2394478403991ca00e400583c903be00f43d5889d003a0ea416882451366051404e896900fa011a01cc8e505a200f444e81df11c2005c473854d00722fcc3a6874f052a092447088b50f8e212424087ab001604fc0b280ad0cee2a4c02c8a89146a0a0c3e785f906520c942848437036e32dc3cf86db04ba096c211404198c6229201cccf5001604fc01e88e111ce153400b816504f60ee401c803d11c209ec00b8165077233d4005813f11ce153444e80bf008205d40aa81dd171a157451a837b012e03fc4b7871a8083337c473854d00ee2dd45fe8b4914c2055c470879907261fac01e824315ce085c1e2805b18ce116c00b8c8d1a3a239c2c68a75018e2ef42df8c0508d615243e283af17922cd42bf4039807205540ee855d0d7d00e600b88e10cee01044734017807a002c09f88df002e04f444e80390e9227841ea88b301a20e5c05381d706660b9c47340398016005c49a805f0272237c068862907a6077c4728039095a0b9c473401791ca002c01e8079002e05143d583ab0152123c4078742802f002c03c89b311be05140a388e7017e00f4168824502f225c40b9807d0e862bcc0da88df072e157c2d5801680f3239401e88e111ce2c0446f89fd00f2337c03b808c80f301dc66f8c8d00f200f44708b0111ce2dd468e8b35054101e646f800b11ce0dbc472830700f20bb43a1403d880200f2085ccf50b1a1e4201ec03d0306002a054c8e711ca26cc0a289d90e8500f6005803d11ca051447187430c42239a04ec3a9074e08dc0a288e513660b443a18ba9015207ea01ec8e5001600f447188e7027208ec3a1403d91ca01dc04e803d025a238204ec8e500ee0272063ca61042e2ef42b2409d991a00f447084fb14ea238c3018c6316ea2ff45a48a6102ae1e641c987eb11ce027468e8c4f0bea2b9c10b8bbd063a0f1402d85bf09da3014323845b016217dc5888b4510a631ac62b83af17922cd42bf403d91ca002c01e88e711c6031a01ec03d021623840d088e48217)) (q (ReplayFast.packedGroup 6 0x1d2401586c510a2278445788a7093a113c4f6403d8036227424087ab001604fc362803d11ba199c21481170d0e2f3201ec0170e5230445ba8bfd14c2055c01780430bea2b9c10b83c5081e1fac45e800b00ba2cd44c18c6717720b1459e81390036323427d8d1d10a21b144728c630f5612bc03b8743149229d45de800101a6301427c84c3023610d458880650d6e239c66f803d02ca113c362867704f60e2c28f80ee807b2d2c19f803c80cb323458884671a3a1d9201ecbc9025e3164635803d0c061634626875680bb005c646872918222dd45fe8a6102ae00bc02185f515ce085c1e2840f0fd622f468e805b006e319c67a8bb9058a239c66f858d0ff616fc59a8b3c808700bc0b28017089e002c02e8139027e006c472813b11fe032c42886c5113a12043d584af0e862924000804311ce0dbc176836306a6071c0df835f1542147c14a846d053e1ad2021cbfd002e30445ba8a6102ae010c15683c50016017459a898318ce2ee427d802f15f2006c1218ae703862cf4472807714ea034c60284f902361ca420787eb117a0b142618c8d1622119c09c8743000201f42058cf503b6019423c809880cb2d2c43482bf025e158465388ed0fb90176021800b027e006c01788e110a21b14472889d01b2113c0b287d70cee09ec1198a93059207644f089ff0d261a640f085a503ce113416c8625017a041a021c01b11ca00bc021800b027204ec47f80cb113a12043d5813f0486059402e816100ca19ac03e874311ce0dbc3d0853306a604040e381bf01ee25d41af8097061e2a4a032c017089e2144362800b027e086c28484370d6a13cc467405d82720bdc3a14043802e002c09f801b11ca22745ba872918222ff4530815711c22d24021879900ba1b14240800b027e199c19b868715a501761c98cf5191a2b9c3f588e719be085c45e858d078a016c59a8c67167a2ee42df82c5180a13e4261811b15de2c444748bcb0fba15840978bc900ee02ca017c01b113a12043d5800b005e237421d86670852237409f86c510721a1c281402f91be27f400d802f0e92005c6088b7517fa29840ab8afb034e2274240800b027e2c04472802b13c223841f18b35115e229c09c813b18ce2cf424e8bb900a2239c66f8ae701fa16340e18d1d0bce301427c843500ee005c3948c1117fa29840ab88df15f6069c1e2840f0fd622f458083e318ce2ee41628749001604fc44e89e1116633d453a8c8d037100be00d889d09021eac005813f005e237421d8667133a0f74309849900a31b14461402f91ca01dc0178d1d0036323446f89fd002e1ca46088b7517fa29840ab8afb034e0f1420787eb117a2cd44c18c6717720b1459e8c630a7a090c2f38039180a13e4097867d023631645888c6b11ce337c01e858d0c06313443f402f801600bc09c813b11ca23fc46f88e70bc500be00d889d11c200bc02881610f8e2fcc3a7805d11ca01dc0178cdf11ce323468e8b75166a0a8202ec24f11b9014600d805111ca01dc46f802f191a27f467a801b1a3a005c3948c1116ea2ff4530815715f6069c1e2840f0fd622f402d8c6717720b1429e8243188a00e42df812f180a13e426188e70ac2046c2c6806480a3090c46e402f805e005c00d800b027e010e470889d0f8e2fcc3fe8807103e238445a82050d8e2abc549852d0d8500be46f8cf5002e1ca46088b7517fa29840ab8afb034e0f1420787eb117a016c6338bb9058a23843cc8b4911ce337c2c688e5166a2cf42df8c0509f2130c08d845311d232345888bcb0fba15840978bc900ee028200dc8e500ee00bc62788e316ea005c3948c1114c2055c53a84fb003634746468051005e006c6468d1d09f6313c4718b75002e1ca46088bfd14c2055c4738cdf166a01c446885c70fd61e0445e8c670bee021402186170bea04b42c68cf515ce040c4334043805e005c00d800b16ea347402e8b3519be239c6088c4f0e522ff4530815711a21fac45e85f7191a29d403885c70f02319c0428afb0a7a237c27d89fd07de13e40e983bb08a2238c62b88a916221b143dd8043017e24d42c680a700d21844086811d0646082c4298845025e00e407080ec80a32374572805103421f0c10b88df15f623845a583a10192038c4738089117a021466f8cf509f217dc074405d99be323400b86c500561eec27d8a75189e238c3948c11001604fc5fe8a6102ae23845a48799116e04b4249839311be2bec3f580b90a7a22f41e2805b097217dc63385bf010a13e44898c5715de22a45888765108e26fc1cd85270e4a1d0423d84f3094e19b433c8546803700bc00d8079002e002c00d802f00b901e662780170e5230445ba8bfd14c2055c59a88d10fd622f42fb88e300e22b9410b898311ba13ec53a831d177a0d7430480851226193c27c8c571152337c22988e700a206843e18afb1696323407180a1162233d42cb8bcb025e24541c8405d827204ec47f893511ce012e362802b01961eec40984e111be2144421871702a600244b987210c8a1ac423d8489094e139c3378546803700bc005813f002e238466f88e711c6180c6278b7514c2055c53a84fb025a237c05c83c500b6319c0428afb0a7a12e42df84f918ae22a43948c1117fa2d243cc83930fd622f42fb8913191a2c4423381a10d8a1eec4098b35071e2f240978845122a0d3467380e50e72) (ReplayFast.packedGroup 6 0x4bc62c805d0902227437484930c5500ee46e843b0cce20e428d860d0b3e135c01d88990b961e7202eccf511c6313c48988a9122a2bbc58888c080af04f447088e711ca05140a3893701fa021c46f405191ce337c02888dd15ca03ec41c805d001604fc00d813d005e2384245863911ce014446e866702ba22dc31580ab085e237c4ca8199060620e400b86c5074e0ea4437886d14ca038c02b405d89322abc01780170016006c5308217035613e46278c57191a04f4470805d11ca1394257807d02821c3202ecd1d0bea1c7c032405791be296c19d405191ca00bc03480170016006c02e8051155e20ec41a84810f561b1409e88e1027e0e8c1d48749091e0c4c15880970f0a1bbc42686fa80a3005c00d800b126e051c0a2802f11ce017402f8d1d17fa30445ba813d14c2055c59a807100b6319c5dc849900d201440f484f9180a10d457386c500ae269c03687bb137d01b62c6802f0f1a005c3948c1116ea2ff453081570016006c59a88d10fd622f409e807100b6319c5dc82c51196337c6468aef19ea23a44708799169224dc46f8afb007a27f45e4812f18b222a45888bcb1a2a0a440e48ce715d601dc03640578f56015a036c00b003604f4470879916922cd45ba80170e5230445fe8a61039901a603488e480bf0bac02f40698036002c09e802f11c2021c00b800b003624dc0a38145005e239c02e83a900be34745ba813d189e337c6468499048e16fc27c8c5700ee019600b8b750016006c09e8a6102ae2cd4038805b18ce313c04288e311522c443948c1117fa23443f588bd17720b144898aef0d8a00bc4708799169224dc05087bb179226fc2c6812f19ea23a448a866480bf1b141b780cb11fe0d8c3dd885b12e6237c07e405d91ce017400b800b003604f401788e1091618e409f88b7132a18ac015848b0d8a1eec1ce814d0cda19e43ca85470a1620c442089ed0e3a16540f1811e80bb002c00d802f027a23840a28147027e22dc472842f11fe237c4094043895e13a201ec8df15f60242017c00b003604f44708017027e00bc4368881007a017451f804280bb2374333815d108e1b1447080290bba12645e981e48087010c6468d1d007a006c63180170e5230445ba8bfd14c2055c0058b3511a21fac45e813d00e2016c6338bb9058a23843cc8b49126e29d42e384fb006e16fc46f8afb0142301427c84c313fa2f2408d806d025e2c44233805d0486239c66f8ae719ce155c39c8a0f11ee0a8c2c6405d8016006c0218c8d1a3a24dc0418ce90e72239c507805d19be23da02ec2a30b19010e017803d00ba002c09f801b10da04f447088dd0cce057443e8145028e070404d88e511fe010a02ec01b007a132c017800b110221f443a83a9074604f4470813f0d8a201c40f80290bba1b1c16484a30a5a025c36188e7013612641b7865311c500f600d802f10da002c63180170e5230445ba8bfd14c2055c59a88d10fd622f409e807100b6319c5dc82c511c224dc09f8cf5007a23745728667042e05740d58c0509f2130c08d805d0016006c09e803d027e00bc43688e111ba199c0ae8145028e237433388070382239455788ff11c6239c11a874280bb347441c8c8d1622119c4738cdf0b1a2f2c4748d15052207246738ba30d822aba01ec71f007a323468e8cf50036005c3948c1116ea2ff4530815700162cd446887eb117a04f4038805b18ce2ee416288e10f322d2449b85c700be090c2df8ae7180a13e426180b302362f24588812f08ce158465388ed00b9017e471801716ea002c00d813d14c2055c59a807100b6319c62780850162318c3948c1117fa23443f588bd17720b1430188c51622119c68e88e10f322d2449b85c70b7e13e45d18ca709aa020c0978bc9014202cc2fa8ae680bb239c66f858d063d00f600d802f1102002c09e88e1028a051c408881f11ca23fc2ee86c711ce13944098ab0805f002c00d813d11c22dd400b802f007a1f1c3fe8931107207a427c8c6311c62ff46088a6102ae2cd4038805b18ce2ee4602811b189e315c0c88cdf1a3a1ca446887eb117a0b14261845311ca2374573860318d601dc005801b027a23843e387fd189e337c473879916922cd45ba80170e5230445fe8a6114ea13ec01b88df15f627f41a583fb19ce1ce43be84b0807b00bc005801b027a238401e87c70ff900f6005801b007a00bc0a2814711ca23fc021c00b003604f447288dd07520eac1d18145126e017c47387b311fa04da01ec00b003604f40a38145005e24dc47284cb10e6239c07e402f805e00f4473858d19be323447284810f56347467a807718c6005c3948c1116ea2ff453081570016006c59a88d10fd622f409e807100b6319c5dc82c511c21e645a489370b8e28cc2df8ae7180a13e426180b3086a2bbc5e488e9025e31641d9825306c100f60178d1d19ea006c0058c63002e1ca46088b7517fa29840ab8b3511a21fac45e813d00e2016c6338bb9058a23843cc8b49126e238c6278603010a23140588c8d1622119c01e8d1d0bea07a44738cdf09f21634067403d91be2bec0d381ab09f22e8c65384d5010604bc5e480a100ee2392017c00b003604f44708145028e24dc472802f0486239c13d88dd09ca03f446f8851156500be471800b0036051447288e707e61d0a00dc00b0302005c005813f0036120444e802f007a)))) (q (q (q (ReplayFast.packedGroup 6 0x23944718b7514c2055c02082ad078a29d427d84e30f02319c627807900462be429e803500ea1aac058860318c6103c22c87790bee2314473858d19be33d402e8cf511ce163466f88e30c06318c6278a6102ae010415683c514ea13ec2718781081e2dd4633845900f21de42fb88c500462be429e803500ea1aac058845311d22d2c4708c8d162201ec03e8b351796067406d87dd11ba2b942cb867280bb34744308c8d00b900d62ef8799004619dc471860318c6313c530815700820ab41e28a7509f6138c3c0840f16ea319c22c80790ef217dc46288e70b1a337c57c853d19ea00d442887d70cee238c119800b057a113c47381c505c607dc02f83f90a6e123424386ad12aa289451e8551103208fc46e89210e76015a01acd1d191a01b401a8861034a1aac5c9808110a22be42dd8551084e16545ec857315c9020604088dc806b01e4473858d19be2dd4530815700820ab41e28a7509f6138c3c08c67081e2be429e802319ea017401a85bb0102237201ac07914c2055c02082ad078a29d427d84e30f02103c5ba8c6708b22be429e803481032cd4069407991ca238c00b800a80eb2d2c5a988e109de2e4c50589f902d501b6472800b0d921b3c23c88d280bf002c40e881f03ee01fc1fc81b08093279c64f404196ea13ec53a88e30c06313c0118c6319ea002c530815701720f1402f815511ce337c2c688e5191a24e41a28b351a3a2cf44c180f318ce01043bc85f7118a1d9c0d286ab0b7e012446e8ae505a501a647288e1032a0e2402b81f705f21abc469827911f1014e4fe8b7500a501964f78a8480bf017c68e8a6102ae13ec53a80b9078a2dd447180230016019446e8ae713fa08c40638b3506ae1e04079822911ca005c646803480cb017c27f802280bf2394005834511cd017622c87da80471aec011405783ea1d0a017cc110555008e65288df0016239c017815511ca0d1468e8c8d0b1a337c5ba8a6102ae2bec0d383c5081e33d453a853d09f612e43c08c6707fe015c121802280af2374573803913fa2cd402881f9180e11ac2a4805711be002c473802f02aa23941a28d1d191a163466f8b7515f633d4530822d00d6005c4708b49189a1e6425f841118a2223a02bcc111175014646f8afb07dd008e46f800b11ce00bc0aa88e5068a3474646858d19be2dd4530815715f6069c1e28c6319ea238c627860312722cd438f8b3d130603cc53a853d18ce01043bc85f7118a1d9c05886ab0b7e179c02488dd0046143a020c8e30c06313c2c68b7518c633d44728c8d12720d1439887791a3a17dc462876701621aac58a85be807b04642ed80ba806b33d44738cdf0b1a1f6c59a8438805f2dd446f8a6102ae2bec0d3802f18221ca401e813f130e17a42f585df07420f8c0cf88bd18ce29d427d88e5006a04fc46f85df11c2065405383d300c205a42f586c510720cac52d8a6501160cd4473403591ba2b9c4fe80bf10b217944e0866b058a010401a88dc8083238c3d5848106d6142201ec03d11ca33d40178c1119be239c2c688df00160d1468e8051189a2dd4530815715f6069c1e2840f11ba27f457381c3188a1e0463383ff0ef217dc03b804080a7065c20f404196ea29840ab88df15f6069c1e288dd13fa2b9c0e18c450f02319c53a803909f6216464689c1180e1784020405191c625c4472404f91c61eac0058215041a2adc1248ba8807b239401e802f00ee237c00588e7068a347457d8a6115ca070c46e858d19be2dd40ab81a7078a33d453a84fb048617b46468781166a319c079835d0fb6193c2df403d805e1ca46088b7514c2055c46f8afb034e0f144fe8b35167a260c0798c67117a013c01e88e4809f2b9c0e18357083e270416288e5006b2dd4530815711be2bec0d383c500162cd44c18c6713fa2b9c0e18b3d06ae107c4e088e706f202fc2c68cdf19ea08cc1a287311a3a014403a82d5006a013c5c8805304720a4c010874b031e062c1ca838318fd014601c8c070bc23234020403d8486002c473837900a21f543e887311072199c46f81c50d8a00f41cc856f082611d430383bd0ba61d0a01ec8df0016239c1a28d1d16ea29840ab8afb034e0f1459a898318ce03cc2c68cdf005e33d401e8c8d0fb5014646f800b11ce0d1468e88390cce2dd4530815715f6069c1e28b351306319c079858d19be00bc3628cf514b620942b784fd007a32343ed403d91be29840ab8afb034e2cf44fe8b750b7e0f4c2f3819b0a7900ee4708b490f322c1a017c02f11be002c01d800b03de23ac472403b91c6242c58c83c108c500be68e88e719be00bc472800b03da0b44469402f91c63134472802f00162dd446f8a6102ae2bec0d383c500d6016c63388e10f3204cc5a4858d045a33d44fe84fb0486323457381c3188a16fc0fc85f7166a00f45e48c0708d60104628841100ee29d2017c97111b9006e4728017923a24e2005c0170306002a00bc6c50016006c09e88e100a218dc017813f116e00ac01d80510016006c09e80290016006c017813d11c22394043800b002e006c017805100ae347409f813d11c2239c45b858d19be18dc3948c1116ea2ff45308157166a23443f588bd00e2016c6338bb9058a1e645a48145126e091c2df8c0509f210d4646805d11ca1b1431b866715b6146c23a860d10de21b44e380010e850176573803d1792) (ReplayFast.packedGroup 6 0x13f426f86350c761ab446488c70e7e20a45228053005d027600588e70e62001436887428133026404e84248177180c38140b9862e115c60384108167041413540af82ae069c15640ad9a2e1e8a055cd150f4502a667388f6813f301c235409d9a3a30e204dcd1d07a1026668e885e8123127c22e408f8bee1172046c2c51189022e18e8780810f31143c0408598a23162041cb310d05018603088e481031954348405787d6015a037c16911c1004e46988e4801f003c009406d82723152004c7bd0011005600a808e80d70554503406591ca001400583ed11ce1cc4032807d0ad10196473800b0e62238c121800511be2374368874280c711643bc405d8e221cd42d7405b84c20d4a02bc2f500ad014e24087af0c61012e59a8a6115ce085c59e806311b900fe0658562805f15d425e40238d5a1482002c03f0009007e2ef86371401001638f88e70046001400f88dd1602238447286490015009660883210b4d007e4728a6102ae29d427d805f078a008c573831d0f02103c5ba8c6708b200943bc8c4f0bee238c5de88dd1822007c0aa800519ea3234017812d02062d2c35588e719be163459a857f0096239c0118005005e04b446e88e100161b54030404b95f2012c15f8d1d0bc22192025c00b025a238422788510f76207c40e81f715c21a7419e8199009500be00f800b004623746468a6102ae29d427d805f078a2b9c18e8781081e2dd46338459004a1de462785f711c62ef4608815511be00e402985e10d56315c48988a91622119c473805d0ec9008e121806b003e001401288e3005e239c032805b00da065400588e5057a1cc41f2823304fe2ea43a186c905c2008a036c005003e009401788e700b62d2c00588e5068a34742c68cdf191a298453a84fb00be055c1e28b75166a03cc4c18c670ef2313c2fb88e31822055467a8afb0a7a17bc05086ab107a315c2f085970c922b92035c8df000a0094473806905c2002c03088e480d30e74356802280b7002c471877f016e23944d08667116e177c02d83bd10d6010e24988e30cce1eec0058aa90cf6120c14c8797029a273c02182d880cb002c47288e7005e04e4030c7310e85016e528805b0a261464306405b94a218742528512805f00144708b0116ea13ec5308a7500be001401288e1025a2bec29e84b90b7e1e645a48b3501422f246038157078a016c6338c111382002c2f08435081e11643bc802f11be007c67a88e3189e244c62b88a911ce337c2c6886111ca01761a28d1c80ab238c24084070b6e1252012c05511ba002c47388e5004a192447040558486002c00d88e2807b01ec4724025800a2c04005801b11c5007e00f88e48047117c351803c803f008c00f824311b9007e03b8025004600143a48b0b073a1eec356801f144a1a8c14a86c70591007e5ba8a6102ae008c0028b0109f629d402f83a1004a14746338779073a1d245858c8d0f7630445a588e70b1a337c240878d19ea002c46f8afb13fa0d1429e8b3500a2347401789c100aa1f441dc87c30e12112c5738039180e13ac21a878f18b21a0c11387ab12f6007c3ae40558046001446f88e700160d1405f874916162274444888b115e229c2f2866b073a1ab4240802b115625ac38488a0804b001402a880900aa008c012800480ab008c0028b0111ce238403588de8047008c472403d873a105a011c0770046238401e800b00aa00143e1871280ab237432488e6807b008c4708005073a238c00588df032a00f446f8069001500f601e88dd11ce1b54036804105b60ee446988fb04fe1f9409140418e6223840ca8064807b238446f80a7032a0f4c002839d11c6002c3e188e70e6200f4091813f0bd21f9432b80610d5a01544be80d510b624b419a809e807b238446f819511c61c8c13982770d5e01b4469402394c2055c53a84fb00be0f14002812d15f614f425c8781081e2dd4633845911be313c471800b11ce337c1a28d1d00361de42fb8023000a04b400588e311be177c4738345116e0e743e1888902461d4447d86c9138d008e46e803900a6301c3558c4f11c6323400d8553021500164728023000a237402085f4806b02dc1da8a92800b002c47380050c922382002c8e7000a01dc0208081191a26840aa8a6102ae29d427d805f078a103c0118b750f3200d4473858d19be347467a800b007a304402e8ae7018e1e0463384590ef22cd41ae8b93005e270445d8bc9067e19245a4405d889e214413d86770bbe22742a880b7053a2a4c35689e10b2a15cc2bc840d0b6100f6020808116ea008c00588e70e6200d40f682d100ba020c32481550082002c49c8c4d14c2055c53a84fb00be0f140118ae7018e1e04633840f08b21e6459a835d172607e42fb81df0bbe239c1bc8035113a12042c68cdf1a3a318c67a8b4901662f24603861f08ba21840d282a7102e013c06c806f007a072a041c851134209ec2ef889d0902154414e86ad0af61652040c03504f6008c020808102ca0ee2040c85104f6227425b874d068d01e621688a280eb1d3c625406580ca21ea036c8e1032a283454281f280bf02e4156405d80f62b72020c8e5006a0174473800b00be002c4738041068a0364011405f8c92238202ec24311b9015e0f7873c8083239c171800b038a00d447283f103ee015c06e8576806b00d403b88e4806b00d43b48022806b)) (q (ReplayFast.packedGroup 6 0x43cc8c63191a29840ab802f15f602bc1e288df11c612046268b75000a002c46e8ae713fa02fc0e1808718ce01e45a48c0d172602643e3889d0ffa2fcc0aa8249194a29d401c84fb0052027c001822d00c2251c25787b311ce00640d280951622306c35e8c8d11be23744fe8a6115f602bc0ab83c515ce070c043840f16ea319c22c8c0d172607e401c809f001608b44a3808f0d2e337c04b40038132001403c800111c61f1c3fe8155194a13ec017803914ea237c46e89fd14c22bec0578157078a2b9c0e18087081e2dd463384590f322d246068b9303f2318c6468c4d18221aac025808f18d6106c58884670006239c66f8096812b2dd45308afb11be23744fe8ae7166a02e200cc00b06f2025400c85c0800723744fe8ae716ea298459a80028133239404c83ed001601e412280610f6612bc4718481000a227400e80290b1608ac35886f7058d02666318c4d005e237c46e89fd14c22bec0578157078a2b9c0e18087081e2dd4633845900021e6403c8b49181a2e4c0fc86ab011e3234472800b194a00e40258c6b08362c442338c1109f629d41f680bf11c61204002802911ce0de466f8b350d06000c41f877b0efa026442b85c103661eac21b8c97122d026605480ad013234442c6407991ba239c472800b0c91004666f80968003001447287c7123a000412188e280032dd4530802f15f6237c46e89fd15ce239400588e100f200e427d8a7511c6000459a8c8d189a239c052807d0021029666f88e7015e055c1d0851d18ce070c27781f91696318c60886ab0096023c6358aef0836000c041cb11012d000e6318aeb137a31dc63c8817107e1e7c001808280f301dc472400191c61eac471801d005e237c46e88e1030a19ac4718481095e05bc467850911ca01f403d800511ce0bcc44e82af17ce00044238b5b110605640ad882280df1ecc03c4067828a051c0f84065816a052c053404b982222c2017c8e30486238c017889d000a1f1c424848100162374052852f17e619dc3fe827b0e9a092447283f5052a012c03084af0f6601bc47380670c5e1922025cb7515ce29840ab8217078a13ec00288e3005e22743e380a5160223943fe83f500162fcc1248ca514ea022c6338bbd04f61d3414a88c71192323463180b30bbe19dc297840f11ba21242408c4d1822018c22781cf065a019405f83550f96239c66f837901ea2bbc36c804b0c6e18ec32086ab034a2c4404b8aeb18d6306c5018c2b0d8a277c1078ba880cf22d43e386ed00ce0a9414240959572259427a809511a9026e04d80ab026102d662688e315d62b5c053cc1110c5029646e800b11ce23944708648812f1dec3be809b084a025c1a7409d84560d6a032c1210b49014e3e388c9115a224a017c02f00a6238c00e8005014e238425780290bba001448f88e300ca0b642a7808080a7014c00e88e280a700140178029095e238c3d588e3005e23844738005194a19dc227809d0bba14bc24080b511ca0014424848109ea293c0378053052a206c05240b5913a06b2053c8e1116a2612052c6a513590276002802f11c22fe4471409781561632030c06111c900be01783ed11c901be27a844307b605c42d840698e8a258c2044055800a09f434f871500aa2a02030c1ed1575015636483f880a70b4400581ed048a23745d4807b00fa1ecc16381f102de10fc0628670805f00bc03080530013002c47188e5000a14ac03481ed113a007400486670aa2120412282d117521ecc30c8055078e1e143c489c880c32374029c8e500161924473402f895e00ba006c00d059100be47184810016007402988c9118e220c4728ca5048a01843338065005e077c0f682d1049a2ea403e87b3121a25744738cbb15ed00be47180650cce15440028245113a00743e383cb027a2124240800b089e239c172873102861bd43f1899d005e1e9c3d6805907f21d0c36480a505862ab439f8a1302f623d4326816280c3002c46e88e50c92239a02cc00502fa0b6413e8b368093000c09386d2804b30440058a61004a01245fb405380a6001441588370f8e21242a884d90cce14ac47187fd113a007424085430bd6269404e889500b21e9c3ef85a100de061a029c8dd11ca002c32488e6801b1ab464e400591ca0034470800500a6196c473405391ca025c46e80b700a6001400588e300c2239c39884e5076a029a030c053000a003417a88e1079604f41228491001607dc4ee80b511ce018418880a50fe902d62bb88e6814f2eb406f409791ca238c002801d00a6002c17a803f06a6071c4ba405380a6025c2fa88dc813b0c3437a4097801a238447288e70c92002a037c8e1027a06540af403382ae017c1e28a9b169608c4019821907ee0492032c6670d35014e002800d11c20f2c00588df014e239447382e50d760914398813d032a23bc1f6865b00de2864402874311c60ef406a82e10a72028c551809711ba19ac27e8b670656220c2a180b4801f1ca4300400d91ca001400682fd05f61d0a006c00507920fb4029823d0016003c4738585001a0182029c8e5000a239c029806511be329433b800b03ee27744718481113a09ec00e824501f21394227885108f20a543eb84af1752079c16486ad0f6606b4215836680cb002c473834480a70194471802f11ba027406c402f90a212042ef827b0cce15443998951076a) (ReplayFast.packedGroup 6 0x1a40108baf11c6120444e805c8007000447382eb00160db4472824503ee0fa446e80cb007e00740088003004e0d941c6807d0e860da41f0809304260efc15d80f0803b0004473800b11ca0fa46528245003a0af42ac801f11c10076473800b000223941f481f711ba032c17588e30aee071c00e897480430014005800103ee237c42482eb07d215440348667048a143422788e1027a0f342ac83ad099614ac47183bd0e12120434d801d013a1eb41fc805500b21ac4305876b085a2d6a00fc001000a073c41088df001623940fb82b707f2327423c4017989a0192008c8e5048a0182000c6bb0001003e0058379012612ea003cc111852003a000c8e500ee0004005801b0002002c47381c5000e004400b8b01189e177c00287c714c2055c53a84fb00be0f1420788bf11ca0af46468b75182203ac423812d11be2bec119853d19be007c1fa83e707be09d4401826d173a247c296812b11ba2b9c01c8a2b010e01441a48c6700962cd418a80630d5622a405d8729064e2c442298081122a00ec219892a803f001c008800501d6000400588e7038a005c2ef8b01117e23940108c8d0022001c00b8cdf1602313c000860314c2055c53a84fb00be0f14207812d15f614f446f89fd010e2dd4633806311ca0144355870315de002c00280eb11ce07142ef88bf0f32019c59a8b4901422f2402588a91622025c48a8683003e2b9a010c8dd003f247c2898bf3077a010a00bc00111ce239400c800b003d001e4728077191a000400888e50016005c0038021000a211c36288390b2a2c7446488e719be090c627860318c629840ab8a7509f6017c1e2840f0052000400888e50016005c0038021000a239c66f85f515f614f429f8243189e1434530815714ea13ec02f83c5081e180c6318c8d0f322dd44fe8051010e319c03186ab0f9602c45778b11012e2bac635804b1792019c5a48b35014100a6572808b16ea319c03187cb15de17d457d85df0efe14fc0158667057a1e6459a850f0d5602c4588809715d631ac0258457161a2c3c50589e70bae15ac111872b0c1d008600588e50002005c00380b704861b14002884704660af400888e704ca120c51986e715021a9457a85dd11020102003c00b11ca000400b86c5000a211c00888dd00da1f1c2ef88b511ce071401483f5145e01ac29885d90fb2001c33d8aa90df2030c46f8c43004100a64738005002201b4530815714ea13ec02f83c5081e2b9c045800b11ca000400b8b7518ce018c46e86c50e52211c608860318c6323466f8029001600044728005002e00dc033402991be2bec01c89fd10b2027c614808d001e2bbc0588b11012e2bac635804b189e22743d58bf30eb2011c01488e50016019a014c0290932246c5a3406d8002002c472801911ce007a033c06d0e621d0a00fc3ed0e6215a2008c8e500ee004400f839d0002002c00d80050f8e002c07588470d521b143878a810aaa104c37185130615007e000800b0036239c5ba8a6102ae29d427d805f074214746338ae7177a007c46e89fd09de07e459a806f191a00445a58001000a002c6088617077603ac42386a90e521b144e08afb007211140338cdf0d6e2a046148c4f0d061bac30080bb183621141a8853115de22a4041406f8002238447388e50cb5010600288470f8e25f2008c0010c06318c00f8b4b11c22dd453081570016239464680171822010457d80af0d9a14746338063010a1c7c00c8a7509f6090c0448c4f13821f2c34080b11622119c00888e5010a002c00080170d8a001447087c7108e1f2400f870f003232345ba8a6102ae010457d80af0a3a319c6088b4b09f61c7c53a80891382090c627868101622c4436680630c06318c3e5846700de15b459a833101421adc5e4804b00f10046572801115d631ac0258597166a0282008c0050f8e1b1442387c900de0044473406f91c2000403d806f11cd0216472891d011e010457d86cd14c2055c057851d00162394000801716ea319c031872918c6180c6088ae70386007c46e89fd09de27040468b350d8a00144238c8d16961c7c53a803909f630a400780b11622119c473801115d631ac60d8085189e1a0c3d586b7095e2922047c8e5000223841f6801900f601bc47340818ef61df42c6809a80f331ac575801111cd010600f80050016239442387c70d8a17ec46e801911ce010200fc8df003e154400287c70e1d01be09e8af315c5019e45987c7045e0c6a018c8df0c2e0012017c8e5046604f41e68903120a0bc43a1401f91ba2384473800b11ca192200cc07d11c9000e178824b03d50006471824311c6000401788df11ba000c580800b11ca01f44738040800700bc46f88dd00062394005807d00f6239c0f880670145000e00088dd0006238c00287c7109e231c3a488e5117e1aa4423800b0f7600c424984610f0a1e2465288e700321eec2228a1f0e2a1cd43ce401993a200a4324400391ba239400588e711c21922000c001000600640058005123e199c47184810f8e227400f87fd02aa01745f9874d04922a4c384806f00c10176472800b11c6091400e8061095e1ecc04e4019800a0004001891f11c6227402e8001000a238c3e387fd118e23240018847123e00742ee80b70d5a2bd404086a500322a0202ecbf3016e2a4a00cc5df003e2274333848102ba254402e8ad28007))) (q (q (ReplayFast.packedGroup 5 0x23940028001000e004440f81ce8023239c470800b0c91001e003807711c9001e00380050002002c47281f707e20ad43fe88e111ce00041f880c1001607dc03e807b0e6e1e841a981bd13de2edc15740078006001c46f80050f8e01d42958667089e215444e84810aa200d40118a1300a6225c2be89c90f4e1422003c0050f8e1ff400380150002239403e807b0f42239a003ca6111be29d427d8ae715f22d2c59a88690ed22dd415f8011000d0056005801b11ca0b4400083f1019607dc1b98363009e0d4a008c00111ca0fc4065800b03ee00f403e88e7038a1e842bb400791ce00044728aa5191a298446f88e114ea2be427d8b4b005a31340258033013e001c6318c6b08d22c446088c2902ae2cd4038805f1306234422c81f90122119c00080cb00160dcc00888e50016192466e401198c6298446f8a7515f213ec5a5802d189a012c635800111ca000c3b483f116ea002c0fb8c8d166a00141b183231a12004400b80250ef620fc30d80a910ae31dc63c82a7102e1e943cf80488023000447283f1001607dc1b18353000600143e38075009e05843628a31135220ba007c001000a132c5ad4003801e000c472800b00022ebc1f488e300221eb4471800111022adc144800107d2002c0fb874301ba0c042bb88e6801f0004472800f05fe0c043a1400f801e199c47282450016000400284cb00062204436801d0006220c00a800f000223941f4813d003e199c00080d707d2002c0fb87e311ce24942bb81bd0e85007e4718ae311cd007647085dd003a238c1bf82bd0c0a17cc473401d876a02dc1644015801e2394652802111cd003e007800b11ba23940008668801f000c466800310da22044418001000a132c472824507d2207c40e8873079a04f4257807b00fa0dc41d6800f0002239400588dd06e6032c46f824507d23294002885500f601f41b883fd089e07dc02d8481060a1eb415b83f900aa24040d78199154619ac10d8a6b0d6205fc02c400f91c600bc4734003800223941f4800b03ee007401e807d06e2004c15e800f0006091400a88e7076e1c8c13782710b090076007824311c5005600088e5000a132c00a82ff06021d0a00ac00111ca0fa4002800b01ae07dc3e388e70aee06f43fe8667016e23845ad87430fc60052007c00b0006239400081f7003e00f4009807d06e2002c00081f7048a0af446e865f00fa0fa415a88e7076e003c00e88fc803f238c46e80010006035c00588e503ee0fa400282b511ce0bac2bb81bd0ffa24bc470401d848a00041f480050016016c1a987fd037623841e68a7c8007002c65288e500020fa400288df11ce212400186670aa2) (ReplayFast.packedGroup 3 0x12bc00688df11ce0d12006c00511ba14ac42a86670aa202dc006847508762f3c2c484f30099001e00188dd0486238a001c00b0006001c00d88e28007000c0aa800711c60004005847711ca000400588e70022237c1a2401191ce0054005800111ca07dc00388e304660af41fc807f09d20014423852f089e19dc282869f0c5e002c3244003800600542ef8005116a001c4718001001623940fb8233057a1f1c44883bd051a239c39182590006001445a800100160dcc3e388e70bbe22444718013007a00640228010802b002c47388e511c21922008c3bd04de1a12003c0110016000400388e503ee055447385e28023)) (q (ReplayFast.packedGroup 2 0x2c000800511ce0d12002c00711be000c4718749113a001445989e1073a17a416b400791be000c003800911b9001e003800b0002015a003c0050006237c0008a5f103a238c0018005116622743a487c702ee2224075800e8007001c005801b0006237412188e2800f000c0038001001623940fb80130f82) (ReplayFast.packedGroup 1 0x403988e480030004002801b0015000600088e711ca000c0058344800700c4001400591ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808100400a00000200000a000000000000080008000000810000008000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808100400a00000200000a000000000000080008000000810000008000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808100400a00000200000a000000000000080008000000810000008000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [27, 52, 59, 87, 103, 157, 159, 181, 205, 207, 218, 228, 235, 243] 0x808100400a00000200000a000000000000080008000000810000008000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ false
    have hv : Q7.OrbitH7.ext p d 13 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
