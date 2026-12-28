import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ce33c638c3)) (.fork (leaf 0xb215c2a819) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x14620c11803)) (.fork (leaf 0x19e27c4788b) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xe21bc2782f) (leaf 0x13c848))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x11e88c)) (leaf 0x1ca2d4548a5)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b6354698c3)) (.fork (leaf 0x1c61cc35863) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023e440879)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1021e43b875) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xdedb624c)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1be33c6388f)) (.fork (leaf 0xfa1742a84d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xde19c17827)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1de39c53867)) (.fork (leaf 0xf21d439865) (leaf 0x13866927e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xd159b244)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ce19c23827) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb155b2b4)) (leaf 0x1be2fc4f88f))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x14622c41803) (leaf 0x148860))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1298a2)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 9 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 0 3 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3344684d)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x720d412815) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1a22c448889) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ce394718c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x120890)) (leaf 0x1d62b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ca19422825) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1da3ac568ab)) (leaf 0x2f05009d1342504601c))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x114a27)) (.fork (leaf 0x1021f43d85d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe3dc024e)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021842e851) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xea1942a845)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf21dc39857) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xd85a9248)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb956b236)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x87)) (.fork (leaf 0x15626c45883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xf05d9256)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 11 4 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 18 3 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d232462889)) (.fork (leaf 0x1b21e42c857) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x760dc19813) (leaf 0xda1341680d)) (.fork (leaf 0x11518f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1141df)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11f88e)) (leaf 0x1622a452889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1aa34c62895)) (.fork (leaf 0x1ca19431825) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ba3544e895)) (leaf 0x17a2744d81d))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfe1ec3985b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xae15429843) (leaf 0xe0dba372)) (leaf 0x17e2f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xbe16c2b84f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ea1d439865) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xd4da2246)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1d21e434865) (leaf 0x11f637270))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0xb5563234)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x15226444809) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xecdd2254)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(inc h 1 4 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1be344678c7)) (.fork (leaf 0xc21742d81d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16a2644a893) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1da3a472865)) (.fork (leaf 0xf61cc29833) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xcd593242)) (leaf 0x17a2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1ce1a433863) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ee39c6b8c7)) (leaf 0x14227c4781f))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1021fc3783f) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe65c5388)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c234466891)) (.fork (leaf 0xd619431843) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762744d88b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ee1dc39867) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xdbdb035e)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ba3344e85d)) (.fork (leaf 0xe21b43282d) (leaf 0x126e46274))) (.fork (.fork (leaf 0xca13424845) (leaf 0x11d80a)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2102202402803004)) (.fork (leaf 0x19a2744888d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf45e1258)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 8 3 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 79 [80, 71, 15] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 12 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19231c62889)) (.fork (leaf 0x1b21842c857) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x15222414809)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1be35c6789f)) (.fork (leaf 0x1de1bc3582f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xc3d802fe)) (leaf 0x1ce2dc53827)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b635c69893)) (.fork (leaf 0xda19431845) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ba3344e88d)) (leaf 0x1b62ec4d88b))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xdfdb836e)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1de37c6784f)) (.fork (leaf 0xc217c2d81f) (leaf 0x105603262))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfa1d439855) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xd2d9e33a)) (leaf 0x10e1b1)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be36c6985b)) (.fork (leaf 0x1d21a433865) (leaf 0x1388c0))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb355f2bc)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x10ea1b)) (.fork (leaf 0x18628c41803) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xeadce252)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 5 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 9 7 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 0 7 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x4207c0e81b)) (.fork (leaf 0x1a625c49883) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d639c718c3)) (.fork (leaf 0xf61dc39863) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xcb58f240)) (leaf 0x1d62ec5588b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1be3646b857)) (.fork (leaf 0x390360680ca18822024) (leaf 0x13683c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ba354668c5)) (leaf 0x1be2844f897))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14685c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x128820)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1a233c48851)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x133836))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xa213c2684b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1d239c54869)) (.fork (leaf 0xfe1dc39857) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x12581a)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x125643274))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xbc5712e0)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x5b036)) (.fork (leaf 0x15a2744688b) (leaf 0x14b866))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xf25dd256)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da374688cd)) (.fork (leaf 0x1b617c2e85b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x7a0d40e815)) (.fork (leaf 0x1a224447889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x2023846f8a1)) (.fork (leaf 0x1021c43786d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc758730c)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xd219422825) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x17a2ec4e89b)) (leaf 0x3705e09d1342504601c))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x14585a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe2dbe24e)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a233c668c9)) (.fork (leaf 0xbe15c2781f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722644b889) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d239c72869)) (.fork (leaf 0xfa1d432855) (leaf 0x141852))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xd65a5348)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x102169) (leaf 0x12163b272))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x11b806)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023e470881)) (.fork (leaf 0x13623445883) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xee5d53a8)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 6 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 17 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1be3446784f)) (.fork (leaf 0xfa1742d84d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x7a0d416825)) (.fork (leaf 0x1aa2d44a893) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d239c718a7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xcf597242)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ce1dc34867) (leaf 0x13783e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1d239c728e3)) (leaf 0x13e26c4b88f))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x2022043f861) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe75c738c)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a233448851)) (.fork (leaf 0xe61ac33863) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xea1cc32863)) (.fork (leaf 0x17627c4d893) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfe1dc33857) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdcdb2362)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1c237c6789f)) (.fork (leaf 0xda1942682d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xc05792f0)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19a2744680d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12d82a)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 8 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 4 5 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ce35c678c7)) (.fork (leaf 0xc21642b849) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x760d419823) (leaf 0x12222408809)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xc357f23c)) (leaf 0x1ce2dc548a7)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b635469853)) (.fork (leaf 0xd219431845) (leaf 0x110619268))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023fc4087f)) (leaf 0x1b627c4d81b))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1021e43a869) (leaf 0x146685508))) (.fork (.fork (leaf 0xe214427811) (leaf 0xdf5b736c)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x19e31c4784f)) (.fork (leaf 0xfa1742a81d) (leaf 0x131832))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e2644b893) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xf21d439835) (leaf 0x140850))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xd1d9c336)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23646a859)) (.fork (leaf 0xd219c32849) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xb255d2b8)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x14624c41803) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe9dcc252)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 5 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 0 5 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x13e25c0f817)) (.fork (leaf 0x16625449883) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1d6394718c3)) (.fork (leaf 0xf61d439863) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xca58d240)) (leaf 0x1d62b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x17e2ec5b8b3)) (leaf 0x14227c4d897))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023c4768e9)) (.fork (leaf 0x1021f43685d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe45c124e)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c234467891)) (.fork (leaf 0x1021842c851) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xde19c27847)) (.fork (leaf 0x13e2744d88b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23a473869)) (.fork (leaf 0xf21dc33857) (leaf 0x142854))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xd95ab248)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xba56d236)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x5602c)) (.fork (leaf 0x15a2444688b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xf15db256)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 11 6 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d234464889)) (.fork (leaf 0xc21642a849) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x14224447889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x2023846f8d9)) (.fork (leaf 0x10116f) (leaf 0x13065927a))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc6d8623e)) (leaf 0x1d22a452889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1ca1b434865) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee35c5b897)) (leaf 0x1ba2f44e81d))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e23bc758e7)) (.fork (leaf 0xf61cc3585b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xae15429813) (leaf 0x12789e)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xbe16c2781f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xee1cc1b833)) (.fork (leaf 0x16e27c4b817) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1d239c728c9)) (.fork (leaf 0xf21d432855) (leaf 0x13be70280))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xd5da4246)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1d21a432829) (leaf 0x139842))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xb6565234)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023f470881)) (.fork (leaf 0x1922a444809) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xeddd4254)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 6 4 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 17 5 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1de37c688cf)) (.fork (leaf 0xfa1742d855) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1422741081d)) (.fork (leaf 0x16a2744a893) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da39462865)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xce595242)) (leaf 0x1da2f4588ad)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c23646b8d5)) (.fork (leaf 0xde1a433847) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2844f81f))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x2022043f87d) (leaf 0x14785e))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xe6dc638a)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e234466891)) (.fork (leaf 0xe619431843) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xf61cc2d853)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ee1dc39857) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdc5b1360)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfa1b43284d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbf57723a)) (leaf 0x1c62ac51883))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2402803004003004)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf55e3258)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 8 5 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 43, 123] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 12 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 4 3 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d232463889)) (.fork (leaf 0x1b21642b849) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x7a0b40e80d)) (.fork (leaf 0x11218f) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be33c4f85f)) (.fork (leaf 0xde19c2782f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc4d82302)) (leaf 0x1622a453889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1111d3)) (.fork (leaf 0xca18c22825) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1be33c4f88f)) (leaf 0x13a26c4a88d))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1da3ac6686d)) (.fork (leaf 0xfa1ec3983b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe05b9370)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xc217c2b81f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x720dc1a833)) (.fork (leaf 0x16e27c4b893) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xea1cc32855) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x123896)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf21a432849) (leaf 0x11e635270))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb4561234)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023fc7b8df)) (.fork (leaf 0x15224444809) (leaf 0x149862))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x12a824)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 5 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 1 2 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xc21742d855) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d639c71863)) (.fork (leaf 0xee1cc31833) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x121812)) (leaf 0x1622b45588d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ee35c69857)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1be35c678c7)) (leaf 0x17e2844f88f))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1021fc3d83f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe5dc4250)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e2344668c9)) (.fork (leaf 0xce19431823) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762744d893) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3ac7186b)) (.fork (leaf 0xee1cc33857) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdb5af24a)) (leaf 0x17e2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fa3746a89d)) (.fork (leaf 0xda1ac3282d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xca15422843) (leaf 0xbd5732e4)) (leaf 0x1822844e821))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x6a054)) (.fork (leaf 0x19a2b44688b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12c8a8)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 12 3 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da3446684d)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x13a2540e815)) (.fork (leaf 0x1a224446889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021c437831) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc8589310)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ca1b432845) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1be36c4f89b)) (leaf 0x3705e0a013a2684a01c))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x102a03) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe35bf24e)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233c66851)) (.fork (leaf 0x1be17c2b81f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xba15426845)) (.fork (leaf 0x1b22644a889) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ea1d432835) (leaf 0x13de74282))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x124898)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1c23746d89d)) (.fork (leaf 0x1d61b435863) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xb8569236)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x85)) (.fork (leaf 0x13623c45883) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x12b826)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 6 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1de3446784f)) (.fork (leaf 0xc21742a84d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x15a29416825)) (.fork (leaf 0x16a2744c895) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ce38c638a7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x122894)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ce19c31827) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1de3ac738e3)) (leaf 0x17e27c4b81f))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x2022043c871) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe7dc838e)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ae354698c3)) (.fork (leaf 0xe619c31823) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0xf61cc35863)) (.fork (leaf 0x17627c4d88b) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x145683504))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdd5b3364)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xe21bc3582f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xc157b2f4)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x11620c05803)) (.fork (leaf 0x13e2444788b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xf75e725a)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 12 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 4 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1b21642b855) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x18620c21803)) (.fork (leaf 0x19e27c4780f) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be36c6789f)) (.fork (leaf 0xde1ac3382f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc2d7e23c)) (leaf 0x1ca2d4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b635469893)) (.fork (leaf 0xda1a432863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023f44087d)) (leaf 0x17627c4d81b))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1021e43b869) (leaf 0x146685286))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xdf5b724c)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be33c6384f)) (.fork (leaf 0xba1542681d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x620bc1682b)) (.fork (leaf 0x1aa2744a815) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf21d439855) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xd1d9c244)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235464859)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xb1d5c2b6)) (leaf 0x1be2fc4f81f))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x112a23)) (.fork (leaf 0x18622c41803) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe95cb252)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 0 4 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1b617c2d81b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0xbe15c0f817)) (.fork (leaf 0x12e25449883) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ce394718a3)) (.fork (leaf 0xf61dc3a873) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc9d8c240)) (leaf 0x1d62ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1722dc5a8b3)) (leaf 0x3705e0a013a2684a08c))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023c4778d1)) (.fork (leaf 0x1021f43a85d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0xe3dc037e)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1a233c64851)) (.fork (leaf 0x1021842e821) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xbe15c27847)) (.fork (leaf 0x13e2744d893) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23a4738a9)) (.fork (leaf 0xf21dc39837) (leaf 0x13f677282))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xd8daa248)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1d61ec35863) (leaf 0x13a844))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xb9d6c236)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x4f01e)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xf0dda256)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(prev h 14 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 11 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 18 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b234464889)) (.fork (leaf 0x1b21642b819) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x12223c46889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x116a2b)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc658523e)) (leaf 0x1722a452889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1aa34c62855)) (.fork (leaf 0xda1a432845) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x17e2dc4f897)) (leaf 0x1ba2744d81d))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da394668ad)) (.fork (leaf 0xfe1ec3983b) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x12781e)) (leaf 0x17a2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xbe16c2b81f) (leaf 0x107607262))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f23a4738e5)) (.fork (leaf 0xea1cc2a835) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xd55a3246)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1d21a432849) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xb5d64234)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19226444809) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xed5d3254)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 6 3 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 1 5 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 17 4 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1a233c6388f)) (.fork (leaf 0xba16c2a84d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xf616c1d81b)) (.fork (leaf 0x1aa2644a893) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1d239462865)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xcdd94242)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xee1bc34867) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1b235c6a8d3)) (leaf 0x1be2fc5089f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe6dc6250)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c234466851)) (.fork (leaf 0xd619431823) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xee1cc2b853)) (.fork (leaf 0x1b62744d88b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xee1cc2b837) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdc5b124a)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xe21b42682d) (leaf 0x13b846))) (.fork (.fork (leaf 0xca15424845) (leaf 0x11d88a)) (leaf 0x1662ac51883))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x610a212422843084)) (.fork (leaf 0x19a2b44888d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xf4de2258)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 8 4 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 12 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a232463889)) (.fork (leaf 0xf21642b849) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x19222424809)) (.fork (leaf 0x10d18f) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xc4581300)) (leaf 0x15229c52889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0x1ca1b432863) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1da3345688d)) (leaf 0x1422744d895))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da3ac668ad)) (.fork (leaf 0xfa1ec3985b) (leaf 0x148689288))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe05b924c)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1be33c4784f)) (.fork (leaf 0xc217c2b84f) (leaf 0x105e04262))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1622b41882d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfa1d439835) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x123816)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1d21c434865) (leaf 0x11de34270))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11a804)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13224444809) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xeb5cf252)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 5 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1a62cc49883) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1d639c718a3)) (.fork (leaf 0xf61dc39833) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb613425843) (leaf 0xcbd9031e)) (leaf 0x17a2c4568ab)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ae34c63857)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1368bc))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3946a8c5)) (leaf 0x14227c4b81f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1288a0)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c2344668c9)) (.fork (leaf 0xe619c32863) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xbe16c2784b)) (.fork (leaf 0x13e2744d81b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da3ac718ab)) (.fork (leaf 0xfe1dc39837) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12589a)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ba3546689d)) (.fork (leaf 0xda1ac3284d) (leaf 0x125643484))) (.fork (.fork (leaf 0xca13422843) (leaf 0xbcd722e2)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x6704e)) (.fork (leaf 0x19a2744688b) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x12c828)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 7 7 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 79 [80, 75, 15] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da3446688d)) (.fork (leaf 0x1b61742d84b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0xba1540e815)) (.fork (leaf 0x14224446889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023846c8d1)) (.fork (leaf 0x1021c437869) (leaf 0x13e84c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc7d8830e)) (leaf 0x1d22e454889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ca1d436865) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ba36c4e89b)) (leaf 0x3705e0a013a2684601c))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de3ac738cf)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe2dbe37a)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a233c66891)) (.fork (leaf 0x1be17c2b84f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x20230440841)) (.fork (leaf 0x1422644a889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e23a4738c9)) (.fork (leaf 0xea1942a835) (leaf 0x1418d2))) (.fork (.fork (leaf 0xde14427847) (leaf 0x124818)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1d61bc3686b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xb7d68236)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x5)) (.fork (leaf 0x15623445883) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xeedd63aa)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 6 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 17 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1de3446788f)) (.fork (leaf 0xfa1742d81d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0xda19416825)) (.fork (leaf 0x1aa25449815) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x122814)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ce1a433827) (leaf 0x1378be))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1da3ac728e3)) (leaf 0x1be27c4b88f))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x2022043f841) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe7dc8250)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe619c31843) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xee1cc33863)) (.fork (leaf 0x1b627c4d893) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xee19c2b837) (leaf 0x145683286))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdd5b324a)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1b42682d) (leaf 0x12964b276))) (.fork (.fork (leaf 0xae12423843) (leaf 0xc0d7a2f2)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19a2b44680d) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x12d8aa)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 12 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce33c63847)) (.fork (leaf 0xc21642b819) (leaf 0x12e82c))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1322240c809)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1be36c4f85f)) (.fork (leaf 0xde1ac2782f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0xc357f2fc)) (leaf 0x1ce2dc538a3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ca1a432863) (leaf 0x110619430))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x17a2b44e88d)) (leaf 0x1b62ec4d893))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1021e434839) (leaf 0x144858))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xdfdb824c)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de37c6788f)) (.fork (leaf 0xc217c2d84f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16e27c4c897) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfa1d439865) (leaf 0x1408d0))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xd259d338)) (leaf 0x3603c0588ae1582a048030)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b23544c859)) (.fork (leaf 0xd219c32829) (leaf 0x138840))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb2d5e2ba)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x18624c41803) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xea5cd252)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(prev h 5 4 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(prev h 9 6 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 0 6 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1b616c2581b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xee15c1b817)) (.fork (leaf 0x1a625449883) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d6394718a3)) (.fork (leaf 0xf61d439853) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xcad8e240)) (leaf 0x1d62ec558a3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x115623444))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1a2334648c5)) (leaf 0x14227c4b88f))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1021f42e83d) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xe45c1380)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e234467891)) (.fork (leaf 0x1021842c821) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xee19c2b847)) (.fork (leaf 0x17627c4e89b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1d239c64869)) (.fork (leaf 0xf21dc2b837) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xd9dac248)) (leaf 0x17a2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1d61ec3584b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbbd702de)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x5702e)) (.fork (leaf 0x19a2444688b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xf1ddc256)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 11 7 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1da344668c5)) (.fork (leaf 0xf21642a849) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0xde13c1780f)) (.fork (leaf 0x16224447889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023846f8d1)) (.fork (leaf 0x10616f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc758723e)) (leaf 0x1722c454889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1aa3144a855)) (.fork (leaf 0xea1a432825) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x14227c4e89b)) (leaf 0x3705e0a013a2504601c))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e23bc758cf)) (.fork (leaf 0xf61cc3583b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe25bd24e)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe17c2b84f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xf61cc1d833)) (.fork (leaf 0x1422644b889) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1d239c728a9)) (.fork (leaf 0xf21d42a835) (leaf 0x13be704de))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xd5da4346)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x1398c2))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb6d66234)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023f460881)) (.fork (leaf 0x11e23445883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xee5d5254)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 6 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 17 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1be3446788f)) (.fork (leaf 0xba16c2a81d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x14227c1081f)) (.fork (leaf 0x1aa2744a893) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xced96242)) (leaf 0x17a2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ce1bc34867) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1be36c6b8d3)) (leaf 0x1be2844f81f))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23dc738d7)) (.fork (leaf 0x2022043f879) (leaf 0x1478de))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xe75c7250)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e234466851)) (.fork (leaf 0xe619431823) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x20238440861)) (.fork (leaf 0x1b62744d81b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdcdb224a)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1b43282d) (leaf 0x128649276))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xbfd782ee)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x640a813024043084)) (.fork (leaf 0x15a2744680d) (leaf 0x14c868))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xf5de4258)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 8 6 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 4 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a232462889)) (.fork (leaf 0xf21642b819) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x13a2340e80d)) (.fork (leaf 0x11318f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xa212423809) (leaf 0x11f80e)) (leaf 0x1d22a453889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b2354698c5)) (.fork (leaf 0x1ca19431845) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x17a2d44e895)) (leaf 0x13a26c4681d))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xfe1ec3986b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xe0dba24c)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xc217c2781f) (leaf 0x106605262))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ae27c4b893) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xea1cc32835) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xd45a1246)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf21a432829) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xb4d62234)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023fc778df)) (.fork (leaf 0x19224444809) (leaf 0x1498e2))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x12a8a4)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 1 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xc21742d84d) (leaf 0x130830))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x13a2644a893) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da39471865)) (.fork (leaf 0xf61cc31853) (leaf 0x13f84e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x121892)) (leaf 0x1622b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1be35c63857)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11762726c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1de39c678c7)) (leaf 0x1be2844f88f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xe65c5250)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a233464851)) (.fork (leaf 0xe61ac32863) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb215c2a853)) (.fork (leaf 0x1b62744d893) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d638c5586b)) (.fork (leaf 0xee1cc33837) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xdbdb024a)) (leaf 0x1ee2fc5b897)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1fa3746689d)) (.fork (leaf 0xda1ac2682d) (leaf 0x126645274))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xbdd742e6)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x79072)) (.fork (leaf 0x15a2744888d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xf3de0258)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3746684d)) (.fork (leaf 0x1b61742d81b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0xea1541a815)) (.fork (leaf 0x1a228448889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d639c728e3)) (.fork (leaf 0x1021c436851) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x120810)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ca1d432825) (leaf 0x114621440))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee39c5b8a7)) (leaf 0x3705009d1342504601c))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1021f43d86d) (leaf 0x14c691520))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe35bf37c)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe17c2781f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xda19426845)) (.fork (leaf 0x1722844c889) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e23a473869)) (.fork (leaf 0xf21dc39867) (leaf 0x13e675282))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xd7da8248)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1d61bc35863) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xb8d6a236)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x7)) (.fork (leaf 0x15623c45883) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x12b8a6)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 14 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 11 3 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de37c678c7)) (.fork (leaf 0xc21742a81d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x7e0dc17827)) (.fork (leaf 0x1aa2744c895) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xda13425845) (leaf 0xd0d9a244)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c23646a859)) (.fork (leaf 0x1ce1bc33847) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xb0d5a2b2)) (leaf 0x1be27c4b81f))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x12622c41803) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x129822)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ae35469893)) (.fork (leaf 0xe61ac31823) (leaf 0x134838))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x2023c440871)) (.fork (leaf 0x1b627c4d88b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23b4758e5)) (.fork (leaf 0x106a0b) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12681c)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21bc3384f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x11e80c)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x12620c09803)) (.fork (leaf 0x19e27c4888f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xf7de825a)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(inc h 9 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 0 2 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14f2232c2130531075e0eb89e688c719a4230c90311a1117e3e0845d84120a6a090c1210262069222cc699152e1a5a22ac7c107ad11364f782030899114e42689ea889f279439c882702760ec2226c54f0a7511264f5836f14ca0daa1b7c36f13d510a610f858887d727943d7872307d5106629b89ee87f31fac41243ef91ca19d434c43eb93ca17d44c5873a87d30ca4191819287bf071c37d87210ded0f5e0fe82a287a30a8c52b829c879310041fe819e876b07444f343b3909e2abc42943b190b621640d2439993d6266c426438d88d614fa1c5c8b7117606921c2c3ad0756064a1bfc85113d50dce1d0839f03250d8e1ba837b033d0d567388e8085af0b5c670435185ae337a1a0c2d719b90cf616b8cda86770b5c66c422384462fda197c22317e90cb61118bf28657088c5f8431f84462fba11dc23b17d10c7611d8be6863708ec5f2431984762f8a18bc23b17c1098e1318bca862b098c5e4431384c62f1a188c26317890c3e1318bc2861b002c5dd430b858a2d92183c2c516c50c161628b6086070b145af42ff84862d0a13ec27d16650bee13e8b3085170a2c59242cd85162c8a115cb15059a08ac58342f9859a2c0a172c9e10c0d0b8e402894285bf1b7436f89fa85bb33cc67a82db900e0c2c4f542d799aa000466b42d58efe1e043c18785034a21c443a89fa859307344f3429193ca1d04543873e84ef2cec59e80998c8602644f640af8caa02bc4f44263977e071c5e0423b97ba2f7c0b2c9e702ca1c244f44229979a28f45e7422797f22fec112c19d13cd088e5f581cb17d903d65d58ba9146a2dfa005c00b174a2e4a005c2d501ea0b145b382c116b20a445a4827d1672089c11282290476098c111800b1cfe39f4564400b80162b5a111c22315c9098e1318aee847708ec57e422984522c32112c2251639089e13b8b2a81eb0b14160824304fa0a2c5bd8b7d16d62d945aa8b57169a2d145998b25059208ac1138b05160e2c0457a80f515e50b2658a8b1105910b5616282c104862e3c5c88b7f05a62ddc5b28b5716862cec50e8b3c85a72dfc5b48a2d16d50b361668af1037e2bca166c22715e90b2635c89e2858b2d6c0e48b5c8583090c1488b4684870b0416282430456089c58b8b1916222c145838b0115ea039c57942c585162c9a160c27d16690a46148828b04ee2ca2148c27d166d0a2e58f8003164109f659681c5165d09de1128243163508961148225161508a611d822915f508ee131823b15d9098e13182771cfa39ec563427780162b52131c22315c5090e112822b16110896114822515f108a611d822915d508ee11d82431cf639e4562424380162b4a11dc22315c108ae112822715ed0896114822515d108a6114822b1cf239dc561422b80162b42114c22315bd089e1128ae7044e08a473a8e73157d08a60058acc844f088c56d4225844a089c73b8e751581089e0058ace844b2b74111c9df15b1002e4ed8aca80130024542800a84430024541800a843f0024540800a83ff002453f800a839f002453b800a800f002452d800a800b00145058006839700145048006839300145038006800700145028006800300045018002838f00045008002838b00044ff8002837f00044fe8002834b27844ee89f6833f277c4ed89f4832f27744f089f28327276c4ef89f0831b002c4eb800882fb273c005417b9346002a0bcc91b001505de48b800a82eb205400341739026001a0b8c811000d05be407800682db2034003416b9016001a0b4c809000d059e3f0800282c31f7c00141458fba000a0a0c7db000504fe38d8006827b1c64003413b8e2e001a09cc715000d04c63898006825f1c44003412d8e1e001a095c70d000d04a63858006824f1bd400141258de6000a091c6f10005048632f8006823f1974003411d8cb6001a08dc659000d046632b8006822f18ac00141158c52000a089c627000504463128002821f188c001410d8c42001a085c61f000d042630e8006820f186400341058c2e001a081c615000d04062f0800281ff177c00140f98bba000a07bc5db000503d62ec800281cf175c00140e5800e175400240e3800e174c00240e1800e174400240df800e173c00240dd800e173400240db800e172c00240cf8006172400040cd8006171c00040cb8006171400040c98006170c00040c78006170400040c5800616fc00040c38b620022060c5ab001102fe2c38008817b146c00440bb8a32002205cc461001102de18f8004816b0c7400240b386320012058c317000902b6189800481570c4400240a7861e0012052c2e50001028616e8008813f05f4002409b82f60012043c179000902060bb800480ff05d4002407d82e2001203dc16f000901e60b6800480eb04f4000407381860012038c0bd000901be05d800480db02dc002406b816a0012034c0810001019e03f800080cb01f4000406180f6000202fc0790001016e03a800480b301c4002405580de0012029c06d0009013e0348004809b0194002402f805e0002016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x940a289e313de133c22f898b11ca01540298003037e05a40138029006600e401b8035004a04840a289e300a6000c0df899b13ca27bc4c5845f099e150409488e5104a04e42b381311206279c09289e513de262c26788e51206141422689ed152e0e8c27f857309b904964f485630aca15d4334869b024a0b4454986ad076a08744e083ed06ca201c229412593d204c4094857713d204bc092812708ca14c44e082db07d905a64f5836f06d6144416d83e113ce05a44f743e193d20f8438281310a6213bc09d8929032e0444087877b05a20a721f0c9e911ca119c54f87070a3a2394494894d07c2149c0d2451d832e18bc0d2882702de2092233c9e908ce0b443e3829c88cf23944f489ef0afe18bc31b8111021e06944f687710a3a27042a9892d08cd15fe4728527034a14742bcc92b1252065a2bbc1970222043c3bd4575875e0e9c33488d48a8323942a0457186d627aa2aecc351895155e63f82651901149e2938458889b1134334869a8a57240c46c45058a560b1c14e445b8c8e1dda0b5ca8d0d9d05160138029006600d44f289ef08be00dc472898b00a600e40018025037e05ac2ab845b13ca27bc4c5845f026204a44f489e711ca278c26781450a121f4409d8513032e1934088877a828b158c0a282d1053905164f289ef1316117c094813911ca20942b38131025e27a40a2864d0276065a0a2c517104a27a43bd81250222065c0a285050255116e4f5845b08a2278c33484cf027615722b5c8a113d9144e4f7856d07f227b41c9846b0a25159e4cd81448acb27a432989bf0439158e4f2898b09dd157646a81130a3e065a10ec9e90ee61dd4168821d0531155e4f289ef08be23944c589e30cd21a6c3688827104a2a9c0d245418cd2209c34d86d10761147e0a088248a3713444fc450993ce075c52083b48a07251c557894a826304c44f2446593d2279409481310ef1115671581ff1c5911363d787c108aa294c14d416b806a00dc01c8029004e06fc0b589e313ca000c4c588e513ce0b1c4f7851708ca199c29589ed074615cc26e416b804e00a4019803513ca279c23c89e30072239422c416989fe279c4f2816b023a0b1c4f789e703ae0ed40b281630a2213bc0d2816907c214744a2892d0aee113227fc2c708c913f6237853c89bb14ac4f684c913dd0e8e1cd83a311a912de6c384031b1112066fb8df912ce25a40d244798f5e0b1c22a445f8f5e117a1edc3930a6d0f661c98538815f02bc4f1424b9ac635ca123cdc1039e370a11fce4b0a350486090803513ca08fc4c589ef13ce0f6402a802b004a166452b89e311ca118c4f5836f06d614441ed83e512f624b4120c54f0a6d04864f783d900aa00ac012812106de0f6c1f2820909b904860138033006e239401a89e5131627bc4f38053007200a40128003037e1504122824108be091c16889e3015e240c09585050cd21a6c08e89e913ca262c41289ef0ac604e40948209027604843bd87730222065c0a083f9028a23544f68571073611ac29942478006009c0198039006e00d44f780290a821574122c9e51316239441388590f5e13bc0d2811d0cea1a6a11fc9ef0b2e0094015805507b2279c28f89ef006a279401b803300a600e40148027000606fc2a089e3015e15944f289ef131623944f387af02d614ac08e89ed1206209c09083b1047e0b443e381d7076a27a42318a410a12092c1cd84fe847f27944f7898b0f5e04bc38f81290272209c481852b13da199c05788250ace04ac25b883b08f227943d780af13de279c11f8247048a074c281853109fa12042ab447993d21dcc3bd83930aea1d6423c84fc8acf27bc4f381d7076a29042848145032e044408988d50aa60e6c2a389ef0406092c29c45658482117c2ae82d11206159436886690d95159647289e51316240c2b1812913ca262c4728563025e27a44f2898b104a19a434d81210ef604440928197028223622b1c3b1104d15760138029053911e623c85328aaf29c429d45478ef627a2227c46f0a69048641388590242113a0a2c801028a2522295c9e50f5e20941fc87f10c7e18dc295454193ca133c4f14531827204a44a4452b832e069438f812e8a4f047428a424193ce0b1c0eb82410531147e4f5850706d514760b483e1129111fe23f8e548a3711fc72944bb897627b21ecc9e307b204f44f7451992a625444fd4517921a116c4f545158cd21a6a289c54d0a790f860b8817510450a7614e8a4f053105ae3d786670d3505a60b4816b10450f661ec89ef07c2082429c8a790a6513be4f287af09dd142e3c0877a89fb27943d787cd025204e409584b709fa2524282c83b104d13fe0b289ef015e27943d78139025e1c7c27e8949100212dc0cb812b0c6e1f1c4f689e90aa6090429c44fd93de12042998a510a7913be391812f93ca1cf4097873a827304e44f244e38e0a1e043b9413b93ca1c8437c873a826304ec098873889bb27bc29c8a790a6504a609489e489b3198c31644d78a9a14da09ec599096904e609e81390e71133e472847308be1162264c5530983080c29c44bf8aa614e225dc3c114c20f0a25ccdf7099237e225bc833104d11fe727821f1ca104ae23f89e2825304a40958738896b2394334890711a112ce4728462895b262c391897488ff1b1454b86c688e71ebc333869888db19bc34c44678726) (ReplayFast.packedGroup 6 0xb7467d432b8b0a342218dcd0f1a290c6618c831b05ba33e218dc5851a0d0c666878d1285af0b5c18c85a719890c662c38cd286230d4418885a719850c462c38cd086070d0418185a719810c0e2c38cce85f70cf417d85a7197d0bee2c38ccc85f30be4196828b17aa0c6a17cc22718010b36166832b06320c445e942cd844e2ffa13bc3030aea09dc17d82cd05f2162228bc51713c5149e3bf89eb0f061e143c085390ffa06942ff884f0a4e15021b2c36513d1183e1568155046516866c38d8909ba1682298c7fd0a6114f600088010fc5119e0e2808b01050cce000833288a7097c0a7846708a513f64f7854d09f900ae4f783930a9a00ac52b853c8c1b00ac4f74245838a02a40414201838a0802090c95112a6091409044d9838a1362304c69b15221a8214fc8cf153a235a0d8c29b148e0a7a0d7c9e5035e28e40d8453793de14f452b85368a7714ec4f745338a6627ba303c53d13dd18163bc89e88c071dd44f445fb8eee27a22fbc77313d1178e00387d8877b0ef44f645e180021f8a0ffc1ff134d087e10f89c68b5321344f54221844216a22efc1c90cc10b9e00082e68bbb073c48e43b3876627aa2edc85513d5071e42789ea8287071c0a143bb877627b21dfc3bf13d90f061e089ec878b0f144f64469839e11a21e1c3c313d917660e5871c8baf07140414031837e00c20e9c1d313cd0c86002832082ff072c0bf452183fe14820dac1b513c917560d789e480ef000c03b41ab835627922e9c1b113c906ce0d989e484a7094c4f4425584aa27a2170c00705c1095e12b89e886d30da44f545d18e7627922e7c22113950dc61b889ea86cf0d9c4f540098012274a29ac53513dd173636589e28b97071431645c98d9e278a2e3c6c513c5171636689e28b671b244f14313801216ca024c0490bf62792145c31305162ecc5d48bab0db2278a2e1cb690d0a2daa145c28b172506b60d689e48b83238433a88ce8b7f1eac320869c8b7b279c0ad81db03ad16ee1c783c9078d16262c48b1285170a2c5ce45518aa239122dcc5511c8509de13b8b3e8aeb15d45a745b79c42267471145b582a6027c119437d9a8a0df46a345b198fe1e1c64045af9b0e22f46c445ad98fe1e2464045ab800a067a2d3ccbb059632e22d2cc8d191e31fc6408c7314b231aa2d1cd4510ba351a2d0c8bf13f5167e3b889e88b3b180c4f141d583aa279a2c7c507030e13a21b6c7210e4a065a165c2cb13d21f444f1431585660a6a186c2b305360c1e10d821903250bfe32986c485a70db44f542c58e4e1ca40cb42c1837e178a131c9e90e0a1e043ba4243910622040cb423b87fe0fec4fc42299a8a0e246a3422391a22ad4466400b84520c54111823b04fa2f6c131830705fe002c12182c1058a2eec5de82d3061a2dac5d5868b16790c365a18b57061a2dac5d58b4d0d4a278a186cb6516a62d8c5bc8b8b17262e8217fc2ff16e60c3407a8b86860f0c3407a830717162e8c0058bbc862b089c60242299832305c18a8c070452302218ac27d17ae0c741978305844e300a13ec315060a0a2c5d1827d060e2e32182cbb905162e745c9428b84fa2e245c382d304562dba13ec22b05fe2dd2115c3050b1e167413e828b0b1208aa2cec2771681163e2ba8b508b1316244f18b0f0c062c422c4c9eb13ce2c440318b0e8b0f331c0038cc88b0b34040028d028b07278c6da85171b6d160670b898d1c3115464f78e410aa238fa2bfce610442398a185ce69001239aa183c2ff16f20c2c2ba82c116a90bfe183857f04ee0bfa2bfc57516a515de04a88e113d9094612889e884eb31fc13a8c808aeb2d2c0578b4c83a334fc6a88d531a8a351c69c8a6d1a5d073647285eb104901e64f381cd00f207422b3c1c9033d159647285f510490cce180833305cd158e3c187810761150643389fa8a7327ac42688550bfe149c0d2886113f5149e42f85268a63259c4a644cb9bee132c6fc452790ca069228ec6630cca065a289c89913d914264f483650a0b028c0cf44dd9b0e362425b88c513d9096612c89e889af01cc038822e899f14e44f740ab87da02ac1f944c7924a249c0cb44c58e7a279208cc9e30d92046423cc6d30349119e50f823288cb27940c3845f93ca053c0ed81b288a7097c0a7823484030804041444d898a131c0cf444981a203540c943e193d60dc428b89e2875f21bc43c81a4874727b444e8aab113d04664f186c902321b121b5c89b13d90d96128825500f60b46130819e848b1b9c37489fa8243255c4a9895112aa069437081178dc627ea02acdf712b237e201cc8c3118e069201bc92d12e100d61178a19046500ce0c183d080570e4c26b402980f2067a012c0290056009401381bf000600cc01c8055006e00d409089e313ca27bc2cb898b13ce166452b813d11ca19a40b48463104a209c46788d113d605bc1b58511075e25d44bd8721125a065c0898117022a220c22c869f13da11e436886b30a9a27a40d285370e0a27043b8421d9c8e15f472441698a3e233a0a2c66911b104ee1d881a50fca20aa09cc55b0779049e51f81d2824b256c4b089fa8243009c0158029006600e401b803513ca00940a289e313de133c22f898b11ca01540298003037e279c09084490a1215041688245025204c409d84ff13d2144c2bb412193ce009c0158029006600e401b803513ca))) (q (ReplayFast.packedGroup 6 0x20761d881a50fe620b23e6c7cd1059205e1c0819e8f330b1c3cc48159c02380c25c8de91bd91f9e3f385e09027025c3ed41f1985e07c4618481198fe1e2c64044f589ea15622aac555085115662ac82208ac735ac22dcd7b1b190b364f483b10ac6116a115c64d0b3d03d611580f50599024e04986c8901f0d2c1a681ac901b348c69c4743985e1d0c618480b93ca060c3f4480993da024c20084ba900f30bc0f18c308fe3361c2098d888fd327940cf86c90fcb010438e47e39bba37b23f0c98b131a1f5c4f247df860a0cba3eecc5518b91f6e0aa822c8fb331fc3c68c808073361c01c8d888faf0554255436b931625ca08fc56b023e0daa3eac3370662064a103c205040e064a0e3c9eb038e2ab41bf47d399c60bdc67247d185da064a3c2cce30ff23392155c2b7055627e23bec65b0d6e19746d0865f06821df23bfc77f0f091f36545882a8f9727a43c087388f9307bc29047858f0a27ea3d4cd7f1b21021604285d68f33066c14c479380ba035a3c4c36d12e51df63318dd50eee1dee6f087799bde38023bbc61d0c3611fc30f8305047e0cba3bac78303491dce3c185de8ee30b3c4fc476f98ba31ca325c7830c9617ea262c5f3104e043426245e78bce0b0209fc13f025a18123b6c9850ed71fdc084c825021220b23b4c5f10da61a7a3aec9e30da219242e6475993de08243aac5530a69163e276858e8ea727b43fb89b506d51d262fa899310491d0647585f50e7f19043dc86988e7b0aac16183d08217042c084869a8e771b4431e869c8df31be44f44255932e25fc4bd425384a628fc12a47398e0a181235fc2130d7d1c7e4c0897a8e3b27942ea8a3b036904de4f682f307fa0f1209ac137026a27e238dc9ef0ae6132238cc5eb05811c5e4f4825f02b6096238ac1210dee17bc30445ed858e0a921d4c5ed058108061d480d304011c4e0a4818102851c464f482610146094a387c63f0da21a72285c9e90e0a142a386c1a507621ff42ed470b91b6238c28c47098f521c8c3d146f98c8e1e0c2a3c547153e17ea29ec9210a791afe06c86be83d707940f583c88def25544ab81a48deb27940ef8045035d09664f48257144e0962093c9e7024e0ed229ec7ef0a791bce4f686dd0d92024c25d40d78076035c0c280308de305440d946ef93da154c04783bc899313244f746ed8f46084c375c7c713d1085e10b821503251b964f7854f041a14d236fc2ed05cd1b760ed81df0791057e0af81428d9f11f423d81928d9b279427c81550d9706ac52181ac8d93076c0ef819e8d8f025c1de46c588ee1b0e2a6853e8d7f0b1c159818305490806054808b04011af64f2804503be174a35cc09713d91ade6c88d93096e35ec6b28d6a8a7337ec29c46b59bb637aa19ecdd11b5a0cf2358cd8b1b351aae6b48d7c8d2b35a46bc46939a92357216ec2dd1a69189668f8d348b0f347c69d45858b0e161230ccc851931185e6428c9e8c2b0c7c637461398b231ba308cc5918e90c5e18b8c4a8423084461345a7981a309a2c4c21118410cee6068c2086330bec30c8d4a85f70b742d38d3685bb0b7417d8319067633aa16ec2dd1a410bee2c082fb0c2e32c22c0c57f0c2a326a2bfc5750c26321a2bac31f0c2231c218fc31f0b12316a18fc3170b02313218bc227063e30da113c211062e308a108c30f044e303a041c1c501a2023410880828aa327243a4422b84561892166c22b17320b342bf8bb0861f08ac18785751735115622a85508c431154310461d8c3a1882348cdf51c0d1a3e6f98e068d1737d470246639be63812330cdd71bcd197e6eb8de48cbb36941a8465b9b0a365a32ccd831b2d195e6c28d948cab360c6ca464f9ac635d2322cd411aa9190e6a18d548c77350c6ab4633865a34aa16bcca505ad18c665382d68c5f31f4648462d98f63242315cc7d192518a66298c648017002c621462780163102312cb99061d08ae312822b16e118965b68b8486173964185432f9cae0c2a18ece591cb90c1672b8e5c84fb09f461542f984fa30a2005c27d001630b2145c2f9182109f63128305065e0c74145827d17b1189617c8c148c470be4609430b9cb60c2a23fce4d08fd154671e85508c4338ec2a845b99c7216e230fce370b71115670a84548c3b384c22a45419c22150230dce0f0a8114e670685388b07382c29c43519b660d421a0cdb10681091e6d782470b0636ea123c2471b8d186669985a785ba3472196ccf106590cae677832a863733b418d458599d20c6216ec33b0b4e161467382dd19ed16162c28d048b4f343c68842d7996e0b5a188ccb506210c0e65983028b0f32bc17d433b8c2e0cec2c38cad0b4e32f22c3c5871995185e64b86159906184e636861198ae1626624858198660c7e60f8317844e302a187cbaf0599089e2bf8227063e0c5c5e88bad061d089e1138bfc8aff2e5c2bacb6d170109de580827686ab2bfc13b430b86aa0c2c2bf8e6686170c2c737435586aa15d42bf8e648aeb0c2c736445588aa38a42c08e1e88ab115471945418a82389c2c08e1c8a83115471845398a7238942c08e1a8a731154717435186a2160c6df4351848e372a1a0c3410b0636f21a0c2471b910cf619e85831b710cf61238dc4865b0cb419e82dd19fd0cf62c28d0c865b343c68c432b86560cb416e8cfc865b1614685432b9a1e345a18dc31b0656) (q (ReplayFast.packedGroup 6 0x135448c433388e20e441768332845708ac4f444f5888213d229ec8810a79169e2c285a6948b0b2c3e383d09483238433488d2947b146409087b50d3921d643a89e89477262c0b74a378fee26144124a3593de165c29a4a318be220aa451c7f7136a228a517cda1068128b64968534945301740184a2585620a9c4fc4a23931617d44124a2181d6064a50ec16f0349286e4f78599099d28664d985ce942b14d42eb86c29427031c0cb46c388ea11dc0c943df8d861b1423a8192818f032c063874d07bd28463fb8748941f188c32f4a0b887a27e2504c38313ea27e2031c06313cd281e6c68a0591ba367412341f3985e07cc618425384a627a2501c69d150e1a7a500ca7513be239446749ff915a278a4eec9df119e23844ee49fd920623324fbc9af0b9d27d66a286b11a8d0e0e6a38d45070627ce2d189ea93e335145368d46870f0e0c1c389f88d6321741c389ea867b1ac419e49df910a277a4f0c22313bf0e4c4f649dd872627b24edc9ef0a6a29cc29d46898d121a1c2bc49d98e4e24ac4b849d79206275647088d893a726344bd439993d620141cc49d193ca06d450881b2939f26dc46642e393360b8a3c7c66f0c6a1d3c3c749cd8316063c0c945c1872627b444285c0939727942fa87c10ba12726116806f0465271e4f48c690b6231cc644489b93ca17d444d49c58ab6025c11b49118c062a4c302477b8c36232c3bd48919c02186a0e8c1d1112119de33b89109387077c0db49bb91ae2a6c46642d184be0b424dbc8871112065a3c7c8890ca2172a2d6cc7f190216b43c789fa8b4b323c2d28c6918e5269e1508a2b053126964f582d314c615c24d1c7b9133d268640887d90349267e47285f50d35267647088ce932f05240db451b9bee37e4265851a83f7279415985d483f307e40fd89f89233134c0cf8967123125de4658de092db1eb44c785ce92d702bc49a46b991be1ae449c495985ee24c24aac2ef033d253e52e83c0928b27b417989309273239c46f83c0926b0fcc53183f0926706cc0298028926327b41e28a1b077d248e3e3859e923b1eac32086989237000c206819e9233000c0d249179006178248ac2bb0459244e33a891191ca233a487c14d0949243634089e289af27b426b8095078117164f585a31a9905ce416810902e6069223cc6d108f116ce4f185b315261712485c8e511a1241e116807f0461167605b819e889f27bc2a6844e80c7018c2ce89ea920319ac34e48fd85e2128a47ac9e502aa22d601f87d3831e06b21ddc9ed0fa60eea432c9ed012e22d42ad87d394de0ef23bec9ed07261dde2a983bc8b6f072c0d243558b6e21943e98d531ac235343be428b86aa30744f389e51812201c1458c25187119762db87768c47219432e433d8fa6219419e45398b6e14e22c1c5b70b05091e43282468b0b0d54311457f8f0a161218dc785063509de1aa82770afe327a195c785065518ce3c2863285f30d5417c48f386aa0a2a108c27706aa084213ec35504f90bee1aa878504ee0bea16ec27706aa1e1416e461586aa09dc30a457586aa09dc2ba431984ee0d543c283191ab9162613b83550b1116061aa82770b0123be13b83550afe326218bc35504ee0c5a113c35504ee089a187c35504ee0c3a07ac35504ee03d218fc35504ee0c7c63a4629801618a230ec5b70c3911562db84548c4316dc31045418b6e150230dc5b70c3519863e986608cbf1f4c32f434190ca0d021a8c8651b4e0d4246ec7d31ba5232e3e98dd48ff323bc2e742f78ff20bdc4f64053835a014c0d94199832a06640c941a3854228cc15141a18342068c0c9404b93ca13e40d6804700961162464c557191922f628b890311fe27ac18483ec9173069437b87fd129122de4f2804705761b32207cc7f04e63202203c407081e27e245ac9ed012e156c1dd48b1855e06c2260c9ef0ae61302456cbab0db22ea22b1c9ed1ace12dc2b148a18fde24da44fc19b113b0b1c150489b8f7217421bcc27706aa307418b437786ee0de44fc45e591f62362160c5fd0bca0b0244cc9e7058e058c0ea48138ab6204a448cd3113d635446a9888d86fa34e4445cd1b1a4521e66a68d4f06fa346c31248778b6e37c440a86910c42186c430c47f0c3e08fc43048758bee2a8c2cf422b8f8e1d5c115487393161e22438c7830c8e180a437c0d9055e16640d848698a2e240c1b3485f8a0e1444313c98512f5002e1aa862710d2306c433885f001521a617c800a90cf201c60347d39b9a24b46e74355979a055c5e7427784ee17e41aa47858f0a1f4c4f648659b5623c46d448619cbe0c2a42fc28b04f9216633d864d0b9521560aa81ac80a30144012803090a710fc22289f890a3066c0ce89728de3076c378484f91ce10dc14f484d901204dc0cf484b8a2e23fc1fb48219042252a424c67b0cfe065a1efc1970af21c1c1ef464b8c9627a2423c5cd0206171a421c6d30be21da4420ca8f0d3520fe36a86d713f520ee04c8641097504664f181a50bfe046241cc9e30da2191c2e647e1930a1f8241bc82b105a17e44c681ac89b3193426c48358f7217d422c4833900a253a0b7c82702de2092418c5f90bea00c40c789e49047279c02e89e70a1a058c0cc82c8813b278c2ff809c825700fc018409d93c6194c0954085813a0212410c16d1285207e04d819e8efb357c6b88d7f0ef9) (ReplayFast.packedGroup 6 0x25944fd4b139626065a596c6730bd61a62595c7cb05992ca64f5837f151a176a593c2a905860a8238cc6010e312c9625b8d648fbf11fc11f87de950f37a46f68a868c3f187c11f4af98cd223fc46a4a6f90f623fc52048778c821d0458c81ac8b87067c3648045036d087610e887686ab29bc10e835486f32be42e183788cbb087432e469394de1a4a13bc5c315f209da327ca6f0c9d092e537824a8423170c10842dd8b862be416e46158b862be430a45758b862be42ba45898b8616222c0c5c315f21602477c5c315f223ba18bc5c315f20c5a113c5c3044d03d62e180f48abb2be42ae431f95f2170c18f462995f218a2005caf90016314c633447f843a11fa11fc21d047d2c8e5378d5e96432be46284b1f95f2313a58eca6f1ac12c6e15c81dd03652c6647585f90d311d4e4758752895f05542a784ae962f27ac3fe870d151a0dfa58ac6ad0d6616a20b5c16b0b992c4e2bc8707128529564f589090c0216a2303c9ef0c0e295429a4b118cce11e435147758f021dd20a5c14b02852c3e0aa854f0949218647086750bc91d7633a87a28633278c33389090eba046217dcaf914de170c17d869315fe0c62310c21d0c422182586c55718d12c2e6458c550c252c264c3872312e517f648188d084d709ac4fc45e78bfa179a30bc61706052c1e4f28047160905760ae84c2960b27940a58b0389f206b2497c14d125d1c2605b809f033d115e3e3874b0e110c4e22b8312960305544974aff9a5e27c4698421d843a391c4e08e48843b08744f441ef98f216920f5c1eb03de08ea57ec69d15121a82139c27304de067a57dc209142906260c489e682bf052c0af4af9988a082c62348c993d231ac63b88c895ef27bc2a6839b0a692bd64f783a715e715cc5654af193de16541cd844e959727bc565853295df0cb43bc4abf9b1a2afa576c30103252bae23b84750f812ba61c789ef0b321c6a573c9771bdd2b964f7846f15c727bc2b9860c95c30f241df499f8f6e267a513c625072b18642bf408381520e5404143f587ea289c1fb47d788de153c3eb48658886219256fc1510ba517860cb89b70bc12b762e189e3172622b41134acf931a262c4f2860f02aa0ab40c18ace861f0c3c2e1c5c313c52a3e62f8c73151d0f662b983d895b7237c56cc243053d2b5e46e8d3c95ab27b447586410a252b4e2a6846f089e29543034ad1945e1dea3ebc4ed0fad2b3e02982d0899315cc1c98553083229f42644acd81520fb2565ca79099d2b262378a14958f0d8c1348376861f0c3c07a88ad17292b1632988b294bb1f042288aa289af27b41c98553012a135c2008a5d077d21964f682f510c91f4e4f2803b0fa516de20688c30b6d2b0e024804710552b061818c8919392afe5028ddc93fb21244fe43d7855a0f5a55cc5631409068e0fe81a294e3279415681550c1e014c0d989c9010e113447e819e80e30ef403883c4860729c4181457f94e215fa188ca71062118c6538863085af29c416b42fb94e20bea16eca7105b90c66538831893af19a44eb4ab18cd2239446c4aaf8af6028c1f845b78b6e067a556c99b12f52aae163829881270f141e082ef012508862a482208f33165c3cc4397872e22144f64249849a09241644aa982c6130a553c06700d20fb2552c3f700da0fb2551c433071e10aa550c05d106117b615685ec953b17d44f24a9b91d617d434c41d19a7e074254cc155055a081c047822c952b199c3d587a2952316bc6bb47dd991a16942d887dc945715cc38389e8925f156c116489f931a24bc49684a48f33227c51587988e8b30bc3a28c30951f155c6444a8b8a960882543cdfd1bfe01546ec86b4872337dc6fc896907212a166a28d470452205a541c00503492a06330833a84bf097c1194a7f855a272253bc8df053d0ebe6a283af1a8d29d61b682c513ca279c15681b08dcf287c543870e8dc31b84373848094e332ac15f8ca884fb09f460e8c2494df356c6ac8397110a27b21c8cdf7072237e2288c51114db266c4f54a678ce21c6242ec85d070227aa423c9e500920aec0da404d809e01340da46eb85960a9414e81fd0dd510ee3298846886310ac21d843113f119f64f783730ea919e633c867d032d29960f081dd13f1298e31b85ca94c325ec550897094b70c1c361814294b335bc7008d7f1bde36445178976933b090c4ce49bd8726277c4ce89ec801326f40044a538fd6090c2f045ed83fa17b2528c7c70cce1732527c2cb058e17ea526cd8d1b1e16bc6bb86949493025c1164a47855e036414d4a1d823a287250fc63f0da21a7a11ac233143e08d20f7c1e703de0f22510cc7f04de32021e1c9ed0786287c1e24a1593de153c4ed4789930e1e22317c9ab043d18ae317862b18fe320463b8c6b14b231a2465c6c30a9a14da08ec69b023a1a623c2c209054919864f18b930b8603d232fca1513dd188e311866086a30d44330431b86a2197a181c30306350be617c8c3c84fb09f461f466191961982196c8cb1bc5091e1238d8b1b3d0cae1958785065a34b248cc32b1a5123761958d26848f091c46e43419b460d023e0c0e91441144628889e68cd719ac4f146858d0a278a15fc2bf0f822792341c68313c51c3638689ea90e3114428b8a4113c517061d385c08d8f27b42ad86c68de31bc44f246bf90e227a2238c5990d7d031e06780c68723)))) (q (q (ReplayFast.packedGroup 6 0x11fc2dc831d047e0c2a42cc0cb10b12efe0e78a6481af11dc36187d501ad2ef60ef807697771be43e581a497732a4c1314bb793822ed64f783a715952eb60e58a84972320fc57e4b818b6231aa5bdc98516e3247c4bc4b1b963615fa2b3cdf71bf2120426a84d30acd05b63fe816d1299218e3fe886282bf06040af4b6593de084c2cc8aca9173039406f80e311711a466f7821d0d2237746ec8055170123e61968dee8a4f1dfc47c8526967b1b0c57b4b1b974e1862581c21307b112a62548a7909452bee2ff85b2959b37bc1a0897692bb257441f4abb93ce30744038574840330244f289e7183a201c10049f193ca0acc23d431588920c522e2cb2313e2171206cc0d9062929ce69c836094a72c2c2ab8c88948f1b2438e4a3991be233a344c9ef08d605d2204cd871b12102420889f888f727940238b0282eb2bec4f7404d804a0134018416d82ea05b2137c20908fa11ec344417f84de05fa44fc041036916ee4f284f9116916de4c6897a8b1732841884439812a16ea209c4130b6d0af62c58439057912be235844d095d21de61c8b1e8f0325d455d89708dcb081c59e43db8aa60f6a344c7c1053518e61d68acc886318e43c040d381a627ba1b0cd4d16450d7e02381fa81a7034c523821513c50b7e1018573048108ae16f86f684030cec2ae40d393ca1444069818916e1034e4f58a4710ee1444069835f06c20804288854f13ca055444f851110ee279415d8a4713d6034c0aa822b0a9e0d844ec8a8b11be10945b28a38840327940aa854f057608ac46f8689074e109c1988201125a28b4372843084030e9c4f28a8b02aa153c4f382bb12f62eb44c686c308be014c251820f01160804233859d045a08dc4f480af13c61d2c3c389c1148a17ea389c20d0863083c0c9422b93ca00ec19b81ad131a237c5b2897a81a727ac52389e510ee144411588df13ce143c50b850116f61a24529845113ca2dc44f381550e5215845398713038a034c2bc843112f6263458d4a53874e1c4c1078aca8e271b0c17386e503251a2614f89e2884301ac03989348457279443b8a4713d6279c50b8b7b0576144446f8a8b13b22dc439481550a9e108451c892d0af21a240e288cf074e0b9c0c9820d02be1c4c20c89e902ca270411589e294731ca44bd8bad131a14bc3618053036628e40e282db14a60b12210c5170842235a5bdc0d713c6237c14f4a778d922dec5324a47972221dc4f28a470306279a523ca4714ee278a5d9c049008e20925c8c59911be0a7c4f14a39894a128c2948b9090b319bc4ce47818e9e21620fccd871b122d1c208840903f11c061ba83208bb32dac6fc42318e0a255c38087810bb108be1178a3904612ec60a489d0975f157462f489f92e2227c4ba4bad8c4e25ec4c684a48157094c05582d0974f15743094ba5871e2e8e1e485049743361c6c487f10b6d2e7e38289690a052d163238b44944f16e411f4693944e1a4a5cecd251a7116de46385b6973735345918d6a86b3279427c835903590e066a283811a8d21e643c8b22973300fc0d749d193ca0ab40c189d093432d0c00289a090ef21dc470829f13c52e5e47a86c29617317c5854b918136167247ac9e5055a23d25c2c9771c6a2e1245ac8b513c92c2e63489c718e62c2a5c7cd6b1bba35ec503450587ee0fcc17e8504971b32741814b8b8aba317c639459d87ee2a942ce4b8996fe278c5c988ad0c292e1e6bf865b0d6e283c517866312ee2e166f78b819c022de630d8620848324b4120487790ee16644f7487790ee27ba173c30105cd2a2e48f86268a8b15842a284ce857b0af45454877970219d45bc89e50a220ab41048b6d12e225ec3cb898d0a9e055443b822d035a026458c4b838f820a925c0cb7913ca0ab4104829b01d203ac5924b7d8a9e055427c86c309492dee2b08aa48b0316042bf4b7993ca060c4f34b77925a247c5bac4f9161d2dce33189770ef31de432e4b7192e225d401b891f16df26345874b6d925a2bea5b5c4d309aa067a5b4c5f1104d2d9e48f899b0c4d2c964f786c3142929366b68d7b149a2c946c642158d02240c4d9415f842a057a5b2c689119d2d8e5ad8694921f153c48749b391be23624d6c9b3135a27ea5b0c5e313f50b7616e82fb0d262d7e1be8d1a96bb151429d4b5b8c4a1a4a5acc7eb122d2ca6460821e8f771eec2e7486390c62ca2523c209148d2d5e3a6874f032d2d563fa893695a727bc1cd8ad281430a64050829a96a71c5c28447fb800a11e2304c14d028517be2f786d30c111f9e3fd87e6825f27942fa898b025d2d4616182a705411d5e3fb85128ca31d5c32844df89be08244f744df89be138450a49bd874e26f25a7c66913c520e654f883886cb02ac1b24a6391c21a62328c65114c525f6162897c969b0e2c31f83a28ea719043a94b4b8bf22d2647587f710491f7e22a85b90fbd2d1e3f8819f081b361c2068d8892fb26144be48799a6227ac6928d3910f1218643d88609073037c0718b3e823320e408c491b9b0e36243f8891b0071136631b84d882db05b45944b4581c6038423c85c9151a20e25a1cc7f04e632025a0c8ff11b12cfe37b894d0a061ff438281a4967b05240a14b3b937e0b8a59cc7050a051d564f7839b0ea92cde0e481a4966b1ef43da89fa9667280c34f85f903592c5e58b81a496630b743494b2f92be) (q (ReplayFast.packedGroup 6 0x6ca0e8c01b03a108765598ad4840328bc31141d1803200743f441019aa2193a061cb7f13c62e4c5c488ad01750306335885881770e542d88a988123137c0a240678186019c2cc89ee80cf019c46f80c309c20c544418bfb181223cc13e89e513ce201c061806711be0c544418c1d184a21dc63189ef0cc2080462f8c790b4a31a42bf8311192a2e3448c8d1b1a460744005862b0c6634fc31d864f14ae163471a887b1aee22146cc82ad09c203040c18dd902aa153c05d83551bd202444f380c3062a27bc4418a5709c208744f282ad03061a1408082a30af2070c4e9882e843b088c48189e2812334c469c89e304d6346c6918d311a7227ac4f28a570b1a0ab42708e090182279c0c1809106c235141c1838106ba0d6c53b882f0e3a26344bd82410ac22824078873c8123153c4f281551bb2295c6bb82ad16162c7c6bf8df71bf2196c35b84d312d213545078a2f1016246c4bb8019012208742b382371bba108450285291b1a2c3c6bd898d1ad604244498d6484d719a430a891706c20e0c1358395171118567048b0b163e35fc6fb8df90cb61adc4b3896909aa283c5178479123625dc10e8ddd140a36346bd8d6b1aca2254599869f131a03dc2bc897a86ab27bc235856d08310c56270814480cf279c061831510f6221455a89ef00ce27942cc835508c6278a1aac9eb16ee217a033ca570b322794156818316ea13e40aa854f11ea14a4361882f0dea12a40e183d100c2019c4f182370c2a24d423189ea862b13840a240c393ce137c7048bf91102220c4f7820914ea030c4f78bd313cd030e0618d9901d603a459240c3992a27944038c0916de169c43b89e918d223cc13e8c6318ee1f742c582010afe2e3448c800b0c560cac4f781831796070c16180c30d12346c69181d11a7e18ec327887b110a27bc10485451106220453a8d771bd20c545ff8174862b27bc10489e5055a38d464a8c6913d237640aa81750a9e20bc38e847708ea120c27b8027062a2f846fb8a090d860d54030858717fa08b25ffc48b105d2ff62d8839497f726143fb8627104a03dc2634bf989be05125fbc7f7161d2dbe07a8b92905f27941568bf686bf0d7c4f2459f925a2dba198c7f7105d046e2cf811b0c0904fe19882e68237046c09f4bf782aa06ca539ca8503920eba4a5c54f041214d242ac9eb1a620df453948218576215209fc94b104204fc0d2431d80062d0a185c31d06152fd63d5875c97e71a045e4465d863635ec331865c8fcb27945a381f90fc92fc632685c697df240c3e386f90e1914ae340852a8e1b27ac1d8870d0bfe0eca5f6cd8d06812fae1c9875883470b1c0d14be98e120d025f3c7a70d392f9648c8d3c975b2eb41d74be3976606b248bcd3113d634945638d391a360df41b048b9841212fa3f7c4df02890cbe3f78916860b0c141974839907222e25f0c9e513ce201c60e8c09171118e62b98638897f0e4c25f49c7938e2e325d5c8eb0bd6247253dc75514f62b325d4ca7b0a692e1e07a833a96bb35445474533874e14ca566c39b097d22760c1889c826b2eac09a8ba88abf157c5ae465d8cba36345668e00952b1d2c54a45338ada14ca5a2c1831795160e6ef8ded1c06186c22a831d0616289c2c184b91bf92cf668d8ac696430e4c11d83f2963f2c2c5c34a5398aa31743088a52963b36046c84ac78b0e0d8459185a31a62189211fcdfd047d2a6662a8575072a2c344774651958e099c1bb42758cda1942135cc7f190209d4135409393da110c0494a5b802e004c52d4859968a278a38cc015001a2a62332c0c510b118c63328718865718c419542d785ae0caa319c6310c6511fe16b8632863b11fc18e430588fe0c12327cb1d0c9d2c2e58e8d70951f2c746b742f985f22c8213ec27d16410c466518310938330ec58f457d938215f44f44a5d864a2972528cb3d13dd05b60b689ea9197232c4f746ed84161bb2431c86313d515162a289ee87b70f6c4f744c9899227ba1ecc3d913dd293652889e28863220c218415f88ee057a15ec4fb05791d4e3a989ec85cb018c17245b98b722c2a384ca4d0ac5185603987088aff2a3c58540bd8c2a15fa05dc0bb017a12a2491c70712452f7e107808b04592cbe5978df8924727a4329892297bb153c29a412182421bdc31f8afc93ef176470048ed91da27da2f6c1830bd906160c28181032523be477857e8bb317646fb495f92be37e25bcce011c6a2de212bc74b0f450946128806b04ad2ec65d889e494b3322430b41179bee37e44b28df909021b844af81168b7316e454743038cc6354432e8b1d14b109de13b830297b7237c47f88d2828b034c475814513c52f664f487070e9a180a5ebc54f17ab1b0c29a41a3855a068a52ac9eb100a29525e9c9e503062f2c0aa81c313a12f463378673032d2f3e4f488750b8e1c1c07f8196979b15344ed4bcb855a08241504bc991fe26ca324c6490bbd1f6e2a787da8ef3198c3bc4a1991d6262450c4bc78d862c3a30cc55d0c21185630a85570c3128663de8a1891af237c46b414591fe05125e2c8ff1092234a3efc9771bba37bc6f68e011bfa186c2c187de968323843348b409787186c11f445b88b60d02122c09904892f060d98a0d0ba52e0615f871c85170a2c58f4b239a9e2c8a583c9e50566062c58345b99702322228ec4790a3a1a7a11fc4550b06) (ReplayFast.packedGroup 6 0x2c5a135c9e904d61f1c3e5403d81aa00f418b4a1793ce075450b81d697ff1c8c4ba4bfd97f60db44ba4bfb925225ea59bc743166e07a2437c20910dd2fe62c9859e97ef1c8c1128aab13cd235e43d88d695c308640a5464b8c960ec2483c90715c12fce04b86b497df27bc183844e90b715344f743b390b60eca0dbc1db02a206da311c1890a2220e22e3c9e305960b1c31185c697cf266c4b84399864a0e625f0c9ed071e2a523d0c6850f420a8a5d4c9ef1752133a079c0f316fd2f764f281890e3a1b744f34bd7933627aa076c0ed01de0ef2198c8eb0bea264c1984bd393de11bc2cb8174945715f42b68a2b0a0526be37088948f0b0ab43c2498f91d626bc4c787b10b9d02de17b8bf6816302c405b84a2979318d457e4a89951220b2409c2bb102516962b085a4978715cc2824bc193ca05440ed87ee9757238431b838096b32f744f74b418aae1f644f44acd8a9e08243074a4b857e1eac14d42f985f230bc13e88f31812301c5258c308e8f279c4f281e30e8d0dd61ba89ea815702ac4f4425b84b6279a4afc87b168120de3e68836862f00444af4259862e0962476c0dd11d9131626289e4845308a44f54ab397ae27ba552c87b17911bee06786fa94cf03145334a95956627b241cc83913cd29ee55289e68af714342bd4419883227ba0a3c00f028d0bfe17f89e2885710ac4f54a77959a27ba45cca7b13dd21fe45c89ee897f12fc4f7455f8abe27ba299c53313dd160e2c18a768f7f1f1c54a479390fa2d62042c3ad04360344042478d866e1e4a338c7bf0ce105163c6814484eb21fc13a4b7b812a253a5b7c01d003207a25b6c023003e07a244cc9e703062262599c9ed05de0ff41e1442583fa109457a4b2f8daa2f9a38fc9950e3d2c7e34e82bf16650856121821496231b243f7481f8956207c0d946cb8d962792174c2e913d92c364ca89fa935326a44d789fa95bf0d8c1b7c9eb06de285c1b8481b88de163a277c9e5131617d427746fb93ca0db44c586fa885b10d42168a649033206c1d8881902391a8631e86a0903f014c40f46c793da0bd436342e985d20ef244dc05707691bee37d889a95ab27b421b808d07792a26544882894cf0b145334a5593d6266c52a4abf8bea1efc34d4ab593da154c1cd83bc8cc321ec5f9425b824e075402b866080db01cc036825a9487266c48f8a60809f075402782c893231a0448182228357279415d81551042290c0d54975932225d2559c09508020f02554c9ef074e2d92328c3630ca208be04a822e949327a43bf874b06b50dae391836a92ab266c530445383fa0ab42294843855e154c1048a488d6b08242a989068a73239442143f185b620141f8431f8d6a14e212cc31f1719016e0ad81d5010e0962014c05b0051254604a8951045d15de47389ed0792253c1e2857712a9212e1fe82fd1095024e36e8092954b076c0ad81d4953f02340c94a8793ce061c283883885730ae41194a779bd2377c6f68a871c062f0a534ca6906d1296e3fb8a53930a2092508c97513232af44b9481785d2264216ac81710d60b524c8c3e905cd25f60c189e680670acc019497983260fa44afc1991451253e4f6894f077d25464f68073129e24823eecc5d119231e43ee49498c82238434e492393d623ec40285a8924301cc03783be8753065c42483a8922f066c0c1887313c90f1e17a83c6922b26344c581b28b730c24552431f861e1614612887718be0c7c2dc82768c43186c31048ef92362afa476c0df0be22c42459cc6b11dd22565978df68fdf2f044f241f181161fba0f4cc2f1862279c0f881e890b30f2449848219042279241cc1df00ae049a30bc9e507921b7456f455989ee15622aec9ef0b2e1d6213bc30f0b0a309443b833b0aba294c62a857504ee2c3430b48178efe21b416a47178d02095a22bc45713dd1a5e47585f50d2d14265c9858886eb1c5c1ba85088fff18dc54d47ef82aa24521c4c389102d1e06383860488af165c2378174814f15c4053836684e30b2c13842578f8e095a1d2c68108ad0e0623c8a02827f0e9409f437586ea0e023b8c24b0ca919c64c888ec87c30bf41f0465186ea0dec328466182b6067a16cc2d90b3d0b0e16187708ca309b4328438185fa0dc2114c361122e0e041148b4307290cbe490832e8cb723ac50846238ca627a22bdc57b06122aa22cdc8eb0bea2092233c19b0b3613a20f4c1e9033d051e0a3815914b509c60b282c884db09c4136819e841f083c23346158ca60e2c3ff89bf11650b0616081968b4b15a44fc4419840615cc20c422b92a2254c115459f8ad20c4a17fc7c705fd142621585088aff257c6fb442b80ae0dec4d2431588a210aa139cc89062105163c58a8304e5034e4a68a9f129102464f489bf1245019e033831510f60512033c31501a602444c6851100ce25ec0b38883058a25d22a3c91f107113864408883058a00da26fc5f10da61a6a26dc671175512964e4819e81231444033809111020c5444182c513ca27bc2528037161d1296440888308430b143c0435d8f0e02bc1adc54713d10c5626d89ef0a9e11bc4f28155094a1fbc28880670a22247c440888312f909ae4f589e90e962fba120c5f10d35019e4f7806713ca09042cb897516f6167c4b8424193de2794156806713ce060c5e581c316da09044bc898d105d09064f284db02aa))) (q (ReplayFast.packedGroup 6 0x1e8201ec329007905ae0b589e285d7004417542218882088200ec2fd00390536007814c865f032453340cb81961bea0cac87d065d051e0ca8146986723fc4db88d88a57090c29542978c560a5a616c58b05ad0a5e14b82d6969703d42c2447d93d231ac2ab847c953b27a463485b108f919263c1864883f31ca432141f789f206da0fac1f903ea07dc204481f8166207a513c2bf0d951176156845c928b266c54540bb8aea02ea487c9e5023a13bc51d81a49167239433a827690b311dc48740bb817622ca04fc015001a1c4c0f84035813e00d23d9c7b313d91f0e4c684ed153a20923d9c3fd12890c7e18f8a268bc727b41c78b328a331ecc2f1418d831a14623abc9b50ead1e964f6839310b1158e6bb85628bb71d2c3d287c28b53176c2d4411d8bea0472591c9e90e961f1c37c4855900e279a2e2c8550b8a0d822e9cb4b0ba5277e4ef89ee943727bc1d38a1a8c4b0d845918aff0c4930ae1ca8b6f0e8a2682363c9ed08861b1a5c1c9ef0a9e0d525b4c193007e25e2562c015002616645c142eb802a0bac5be4a6d937e2b1209cc9ed011e04e2480c417082a2992274c06906290c9e193819b09d12106420869e8f6b1b543da89008f1701a45b443f78792067c53683f684cb1e2c13289e8917f361c45f8d88852327944c3829096f723ac51d4b698b3217b25afc8f1086617f247dcd3113d618ec3228b5f11b92176178819e8833153c20c473585ee2092190c85d06411cae39a872b12e50a5e3ee858a82b7279c0c1815a846726143f68824829f27ac2288374818b0324062829680ff27940a7807f046521961e48b7b033d20462b98c68852728e444188810525200e0ad87ef8ae60e4c5d147b182b6279a043c08713c9016e4f3805b13d11e9e3d387b113f517860b2886489f7200c2f04221856a163427d82208ddf27b41d086ee82ff076c0a7817e8fb327bc29a892d08de2f9a321c8e115b118ee31d864315fe34f213ac8050f2609d224cc8f714910cee187833a8763239440887d90761124e24984990fdd207633a88fb12150ec61d88b69103930a64f682430ea5275643d89d497e3309443b467993c619e45f88196984f12146fb4c2393da08ec4984c1f93de0e6c50d4aa793d600840118c1e85df22141d3829e803b008c00e82ee94db0bf453642d98b220b6228ac4790a2928ee2fa8a3a943b27bc2b6846b005501ae4f2898b00d511f663b8c8c80e727bc2b683930a6d00b64f583090ada2a9c016406b91ca17d409784c5143900be035807307e500b623e86cf005e00b41b347c38f861e8a59bc745166d30864f683930aa6253a60fc4510bf5306632086a28db7154c53c828d0aed029660e89e713ca30240524397872e0e4c36d4beb88d22992520c6f701a51b6e52089ec831b063436d822a85df0f241778700974b2fac4f7415b82b6076c50b44d9910613621d9c5ff0765076602b81df03b1021e02281df0ba901fe03f8087036525be4b787be8ebb1ebc3ae45d18ba227922edc1070bb51d76391875c956f1e3c1628bf4928f1c144ab891f128d09d64df8275162529e6011801f13ca053c36489d08c9318fc32449cf8a22226a48ec9d103be2792027c511009d0a5e1628ade85270b14116428d931a261c37a428180c61444164427791a22adc467422d930a25d20d6c8ff139d0296403827680d3029448e8297051a0a040d6806900c227bc5658a790ae627a43a5822d02ae05541f541ad814a1e7c48e8293050227bc23786c3004e30444f28975131a05540d64b9782aa014a12fc15304bd2b7e4cd8970814b247405280eb01d21b0c4f7468388a22e92239c5f508e517ee4f5832515bd029605289e28173279427c8a790e322e5a052c91d13de11d423b844914f211bc14b8293051a1a0c1408677182226f44f284cf0ae627a4052825711062204162815512ea08b44c68061035a009c36140a5923a27bc23a847708de30444968a79051a0a5c34189bd099e15cc2b485610afa27944f3890b11ee241447285fd0e3e0a4c14089ed014a27a43e384490d06009c2fc81930e321eac22c869b0d5217ec524876313121fe2052c71d183e1b74244898d09ee30641df897b14ca018428880b9005e02943614c1f93ca05540d640a5805a2692017c0a5005e064a23dc9e502aa11ea60bc9e509f2305c4f24c1b93da0f244a74c198a9a26f41e24c178de21b741e480450e390fe647583f8982b18f40d24c13898a06925e6cbcd13dd30464c58bfe871b15341c646318e5218c229fc1eb04b5026e2a68393013513a6275850709d1026e2b9853e80fb026c03e8a169137279c0ef889a924327b42ad8155012a248411b413f85da04fa09bc9ed071e04da45dc1db0e3917462fa85d08c931b4445d864896332c640da4c0f8d9220ba39cc9e90f161ce23fdc7fb033d247614b828d1429095e47087ab123a095c07b872715b1303658c8a9b035917ae2f58a36938701144e14c0b9392207a480c64112013016288899b1349300e4f6854d109930060cf86c9008207ea049c0930ba90ade15b82a491832124468486593ce1b7450b414d829a005c389854f139115ae43289ec85ff278c48482fe823f047c2b588c103492c5e3618193070a0b9e17582e6871b15b41c64a9793ca0ab436546978e821ee43208a970d2d1e4e4948792862f27ac37c87cb059a) (q (ReplayFast.packedGroup 6 0x3fc16289e90fda2e5c0838a5315120b942fc82d50c160d6c2a880af13c61aec35388d902c2035c2be8bb7126a09ec40b40d793d20b541ad86470dee26144a38bbb02e61d1c435862f16c101464f5816713da15346ec8c191aee1eac01880691c1234c41c984b71ace37a403188e5182227946048183100e23cc60e828b00161844315805113d231a454e85b1172e346c31989e3164638d45c98b87175e31cc13988fb15ae092c32a878504f20a145db89db0f960ebc5ae8d7f1b220c6c081843701ae07446018ad509122f02081cdd902062e242408a590ef2348c4bb8d3906820d842b1405180d211441c982130ae60b1c16c84250816200c15283b500a20aa415a8501083a0f7a60cc03111ca2fd43a880ff1866278a0b3c03112da19d44728bf5119e0b140b3871f0ec9126635d84988b7b0e4c2b982c70c4616f45d1476580621eac4f6854d1832278c48286bb11ee0d6c52489890eca1fe260cc21307b118963128d6a8d2330943484aa195421162518c9e9137e1f2a3cfc79f12e9041e0838a3089df31ac27789e885c720144cd894d025a0b8a60ac5a710ce2eba5ebc79f12e12e5e2cc843307360c942744b8f97ea03fc53ec6750ea22672073c675044623843578c1901ce2b6200ac393002e11d400a481b8ad62e22008c15f159200445b442f991e6002c17c862b1aee232431986450496195450786630c4238046f78977145e36446bf8b5d15ae206c5c38b9290372ebc3a947518ea21c9c5fa4335866a165440d407193da10cc038495b86c22c2a480c361171d21365d68b5a90772394619479d972e1b064f68443011a2b4a356cbe5111900de69180368c0f2cdc5d745d18e862e9a038c9ed05ea15346278071120113be5d78c48898b2ebc30c441d81522c821f5c9e50e060faa09fc475027d106e5eb897a83ff21b44c0899512b607fa01bcb7115fd00c64f7841b13da00c44f286750596018c1c98723083a13142cc85970b260a3c2c6829513c61f1c36089e911a223c462781eb076a144401b8ae2898b106c4f6854d13c61f1c53e89e8883b279439187ab11ca13bc2fa898b1476312c2628c14842f085c4f2441b8cea278c3e386c113d2270411142178e061742018c0310cea23844f186ad0f8e1b042df89e9042e27ba120c99b13b1085e470867508e22342018c9ed0062277c1c7891280631e7447889ed0cea1eac0c18241083610dc20e841f13de153441d89ef00c6278c3038af50d5a11d410b80310d3520ee4f487c713c5090633a890b0d82278a018c5f90061040e08182408f3b27bc3d586750f3a076c41d479d909a018c3ce8c4c909b060c42685f50bf213b40d7483b93da1b740ef883b18062bf435689e2989f27b417a854d078931364f682cb03060ed42888037005615cc4f487c713c511a622584689897239433a86a30d5a278a53ec21307b1132610184c8909b1e744f78c4b125a060c4f682cb0f56018c4268a7d1899213656f8971109a27aa626c183059601a43c24c4b93de27b4015857313d21f1c4f140878552021a569c9ed05ea15341de484d8a22153403c83b51136213436e883b07dd106620c89ee89cb24b40c484e512e10f1e2ad83c6951f27a4635855716351ba62ca8ad28dc31b8424086e9112922365ae888d151d31266398c478aae2b02622cc55187117162e28b3c8b5f16bc6bb8d7a8eef025c3bb4c43878a24c41df809911e21eac34c49239336248a620c72712e52f263d58bc88a8715842a1853698272a7462a87dc96f727945bd8c1298331eac60c42b78b1a0ada2f2c8e50bc930fe6928586987b13b45874c3b91ce10cc46a47bb932626c447187ba801326640044a8593ca13b402947099aee1c222dcc56d0b7127ce54289f284c30404535864e845f09841174aff96ba2a3c535caff1a710b4e1698a6b06d12e5e01e81928a0f27941568b9688cf0cd4283846695f30fe40cb49c193de15cc554483d91ca2be22e8c9e5132617420d3c83d105902d636481a705e602d4251430f861e270460e833a920324043644b55834a1bdc5aa43fd87fa279a61cc61915822c5c61bc55710a930d6603845318d116264f18b93115a1622348c87710ce03d229fc32d0d210ff620083fd0a7d30b647b88db11b130065d388670c25068e0c181a28817077c0ed8682880b1b24202840b14c92f764f7856d07b5232630888c894bf1fdc46f882c90ab31a45d344ab8bea239441344a78956297c253475393d231ac2ab8c7304e503d607a89c1183a2e1a10ec21d13d918a62d38baf10aa301a10ec7f7136a08743a942978c520a5a5d5c00b0c2218ac54e8c2c971b002c308862b119230b236dc3930db5200e40189e684232d2c1084a8f9aa62a3a585cd531615193e6a9864e92333544585463b923218ea5b8c9191a7d237646e863a8623322c1884b1799162e3217cc2f918c509f613e8c608c2309f4631400b84fa002a1bcc3790c21184e1bc86128b4f0de462f430f861e169a2c2c30f0b0903d607a85a6920f241c4f6486590ca27b255bc74b156d2b860c18c00902f1c8c5ee4015802a205a08fc11f13d92b261f48b168f8719ec5d544eb89d61f0a3abc75713d92b1610d8ac494cf266c5b842d98a1e0b62173c32305cd0e361c9838c872f0e9c1cb496d8cea242a43ec9b112d91e8623b8ae08df72b244f744418416) (ReplayFast.packedGroup 6 0x307419d8baf18e609ac03489e30aa20d7471a89ef13da0e4c50e8de9087e08dc00a845f14b20df46cc88f30c222a74005862d04e60cac25b8d670f561a0459187c71c1235dc4728539121612cc240890511ee34c447d824b0caa2f945ae8d7f1b2228bc1a8877912ee376448f816b0e3e292405786a915fa210410480990bf22f342eb847712f1117e4f288071812206a21fc9e90b6231a44f2880718122dfc1878c1d06762ebc63984d914b210fc6ec89e30d0215441ae8539055a27bc4f6839313ca060c4f487c70e9608245db8bcd1776123c24585071242117c2d544d9981227944038b88887f278c2a889ed096e35dc6b38c0911e62dfc1878611153a002c4f485b118d218b44f28807183a0cec5d78c7304e60cac135806906ba158c68d88dd049619543a587c7164627bc1c986810a72083c2408a1d00a237a45fa87290ea238d47048d23006e35fc21f83611a7234c44cd890313d21f1c3a58679041220045db8b2b10ad0d764f1855113da28746f489ef0a9a0e4c34089e5030609ac0348807181238d42cc858d050608dc00a82f5182e0f14621894f087a17e4582871d16d207840ee805f09b108de6cc88f316fe0c3c3088a9d001627a42d88c690c5a307419d8baf18e609cc195855113da12dc6b3868116461f1c3a58e091aee346c29c84b311ba34c41258ad70caa083c5ae8d7f1b2228bc5c48a591a4634e41a8853f06c22ae2107c0e3075e2eb45dd850b080215f44b5408b856627a44f782090a9e0554559808b041e0d7411b4587891a122458841f98f8e1efc3a881f88ac711441928aa28aa327a43df87290f8e1d443d586810e9610c44a4824311c20b142bc86d311b21f9c3ba85278d520d6a27ec6b709d635fa27bcd770cb219546bf84b71aca00da275c91914d62c2a0aecde90a1a0c242b6846b089a057226cc5a51269126e0e785a48933261452f446793ca153c15d81550fc2207c587426b84d627bc2b989eb155212cc4f14429874e0e4c4c889ec84d727ac4f4842913de16644cd874b04122edc13589e2887f35dc6b586b70cb910de29389ea885327ac25989e2884b27940c182b302cd0b86170823a84f334bc4f58be504f1107605184011269102e01e89ed08860e4c56483eb828e300a1efc8390a2225c21bfc4f709e2127424d8c2286830bf4553412d93d60dfc4a68943025a206219cc15f07090cce288891512f50c0e0aa891483ef0acc02381f685cb168c598409393da2794023809285532f0c2038404854b2794379871c850b32041328c7e8503008c01089f281bb036c06e83ae81c7038c07283ae84f7006400d89f284f3168c5ae420b950607a20ffc4310a7a065a0ebcd1b167a161c58541718e1228120b5c8e310f9059e4f683930886011c27c8c4f03a2185a09dc393079224d208dca2f1c6a2dca083c9eb0a2e29a4434410393da15344f28bcd0566122c24786f10f4903fe60a8c7281f302bc0b540e781fe03e43d140898486275a028c6750062014404489e30c021d4410a40898112278c4f589e90e9601440188b8f13de0e94073833513c9039e50c89e90e9613643a88bf501fe15e4073871f020d039e12189b28113115c4f7803100a202244f180e7182211c44f240898062014460889e5011227ba073c75101cd022626d878b14f9014602889ee80eb17e438e405182ce16644f6839300ea13f403a846f0062040c4f4874b00a2278c2ff8b23151a059c2be87cb17761ff44cd896f0e1a034c23388e502e213aa03ac9ed00ea15340b38209143501d608189e9006201444cd89e3164617fc30081670e9627b41c980630afa15a42b087cb062e2eec422813f00ea2394002875d0af22c4c4f2811b12f6060c0b2898d0f42297409d85f903ae1b7421686c9097613a404487d483af075c13c85d482cf014425989e2822b2a045d741038206166402884b313c5040e4f6854d04260f62028c0510e9627a410589ed15ca278c08180510e9627a42b989ed04161834496836b13ca060c2cc836b0e9627944f489eb116612d41448bd7139e200a081c0510e9627a42b9820b13da0e4c565405180a2165c0814107920a1262081c9eb00a200c44f6875d13ca0e4c199846f0b1e0ce45f7405180a2166402889eb13da00c43d588b312da19d44728bf5119e067414482830b2616340838c1113ca145c472867513c6200c35781df0205041e4f4803117ea1eac33a819d1822279447289ed072615340b38635022a0d6c3c389e30d5e2f2435187b30bf21c7440b81e103ba1bcc498843f10a61694083416793da15344f4803117ea03fc3d58675033a30444f2839300c60b142bc871f13c61abc35d890509320d6c4c487f90f0e2fec3b1851105022bf403c83b51136059460186dd03c207743d2887510a615f40834161800a291a083c543090a10a2081c1d10e3a17e434d405193d627b4028807500a219b43d5803111ca233c08a89ed12da30444f2810306b627a40c1863513c61abc4768bc90d461dd415985f90e3a078c0ff876480eb071409f81990a9a01a433687ab1822279408384770f4201d44ed4107838a064c00687d50f1a28a431a85f911ca1a62081c393042615cc56540518cea014206bcde9075e0e44181405193d61eac0188051151626544cc83eb030626140b38c1908a227b41c9806311ca30445fa85bd10fa))))) (q (q (q (ReplayFast.packedGroup 6 0xac4f181430c9a1e243f68564828727b41c9854d0f6615f44f489e30122293c1ad860304e2059402b805d142e07ac49882f705da128449b81431356064c22485c7010a1cf41d445198b8e146232cc9ed07261b042058443189e015c1bd83cb079a0da2325cba513d900263e789050011185e4f6839316de2db40f988531805033632983d5019a177e30b893089370b543bf812511b621243f687cc8767192c4f143a9833e079c24d431793d2031c4f6839313c627ac4cd86590b2e16644818a61125200ac2a6884913fa15f446883b313160ea418b8bfd1526044c131870d0bbe100c35c4659974a27b2325c9e90df20abc52245df93d2191c3c186f90d7e177c49e8b148a9316342a484ce86ff27b41bf844309550c4e167831289b321ec5ed40cd8cf603344db8bc509b224e231ccb4b1725182e305830e8c5f382430d462d8b3223fc46b462b93d21a144248a450e0e21d206cc59901b1188646684710e4a26da30fc54d17a9066e0cd819d12e91756334890a8b8f1f143e789fa87531d3c3a68b5706da18041d445bf96da27ca2d4c9090cfe18042e342c190920b02238c98b1421105e5f28d2309ee34e450783610cc6040c2ea441589f6281c238424f882a105c4fc4249849e092429b8511125a29822a8ca2f11f20d443478b7888e323e42df435d9bb216a2134cdd90aa1024600880910cc2278a073c26913c9024600889e311fe1a04485835d13ca27bc23889e913c600443a580910022039c264461d8736278230bc2f708bd16f61858bed0b79169e01e89ed06e61e720b7cc31166e1cb40b745518aa2205430d84db0b4e0c2a306c3910bb5182e4338bf08c0f136c1c888908bb714fc6bd8a0f0a86176a1aec35d11660042108c0f510ce08422f3c65516ba283c3d485db8cc628bc5c2435d93da278c608835d074a27a22d4cddd0b51046e32a87a9141e046a2dfce010b7e0c122eac4fb145e16f418245cb9122136a2bdc57b170916fe30d84da8b5716ac18545bd8ef6136a2d5cad109b516a66ec8551102a186c26d83050b4f11542c7c68f0af612e46f445879bba15420b5cb5d111a038c0b542479b1a091a196c32d0d1515ee4bb868a8aa325dc6f845439b02364a29fcd7f0cb1142e6bf8d928017002c31644fd801618aa27dce350c39136e71a861e89b302642e543df930e1b6a045c08b188906a654383de816b06a405a44c98cd220ea22fc4fb032d113600786e4841f049c107402f805e27a20fbc18303ed0ece1d989ea820f240c083443f8726150a1bfc77713d90d061a089ea86f313244f7435d8dd227ba17cc28306f10ade0c587a0807b003401e42798d5a09e2141c30f0b4d09ae2d4816d034909a617985868423084443b4257923e25fc4ca897a84a7092c32b4245924627aa11bc9e9137e28c4325420f83a60ed40b282cb10e9039e3d5832f0062039a105c9af0dc61b82008cbd3002107ee33a872300d507e604684ba82d7181c4e3416798d22c6a045c419138d00466088010804b1d0c3a2820a8023022c13582c713ca056c4f7801113da0e4c2b9841d004a279415989ed072615343d9880a828316642b140258f56022c13582c713ca056c03489e3030627bc109801113da0e4c2b9841d15522b2c25a85930b1a0a0c40180a30e3a17e401283ef048a232a092c8f711b6234208ac8e70e75040e6bb84fc8147077c08a401193c627bc0458573155226446988d9913ca060c109826b00d2040c3408807181238d470488df052628e406b822305de37644418881005e2b2c16285930b1a0a0c4ba898d0de227cc0518ae1002207443f28b9305fa212c68d85d90b3a141407a86391aca10140fd803b0d8615ec6f48c1d05f1028e26d85bf0d6629f2023c44d0af500be051802f04a500464f2804704260b1c15b8573002207dc0e8871d010a045620285048207278c04589e513de040c23881f882071a044f785731552095a06bc51708a2088a045c9e5030627bc0b582b303a2049404580d71bb2082408140d7846e366404589ed096e35dc6b3826b13d21d2c4f187c7164605ac4f289ef072603740c182b302ce346c2598d3118d216c40928c1d051630244798611153a045456b8b5d1afe3644517800b0c5a18cc322824b0caa28746f4854d03a238d47048a0f04122b2c5e6857d0f9625dc06b8779003e309c3d2411593ca201c6048273022a31ca045c9e513c605ac11b89ef13d210c4092868100d21f1c3a588df1472088c1778881120a23dc16287170bb625d43d689810efe27ec4dc86050e0e2b6c0df808a824b08dc6cc89e5030605ac15981d104d6278c59189e90f8e3024479800b0b6231a4316874b100e38d44f78e091aee164c147812513da359c0b384b7072628742a68d1b1bd21ecc60e828b0c222a743198b9301ba2e1c5d78c7304e62374125865517ea239425989131a622b5c5ae8d7f1b2228bc1a88155138a1e1c136835b0c9a0b140a0820f13da132c1c8880904d2214a107c6630c4238046f789771bb226141198bb3108e20840ee837e81bb03741074125846e278c4f484310d021f1c3a588df1472088c440890511ee0b1438b85db14221eb44c0877f135a27ec4dc86050e0e2b642f38bbb024a2ca211bc9e502d609ac03489e313d21f1c3a589ef074e16643c6808a82d727a42d88c6913ca201c6048b7f061e) (q (ReplayFast.packedGroup 6 0x39c1c281c501a20214019880b06c610140e181c105fa0bc438084cd020e038c5b58a65044614dc225867f06d22b6c2bc8a2a81df02440ba85990b2e024c01489e513c627ac4cd8903044619ec33f86850af200cc55682cb058e27a4004871f11be2b6c4c4843705de1d3438386050afa153c29b40ed93d221ec5ed87930ca618aa073cb071591038e24b89f0812703b404980d501a21b0a049c091023203b4292858d0b2603bc01489e503061cf404989ed07262794159818301c6308c073848902190466076811901a203543614119812200a44f2818308b903be076802913d6266c08c80ef01aa03443614119925a27b41c989e50566060c2cb852513a607443d98bc10f4a067c086c48d010a1f4c36140ef812200a44f2818308b903b60868a5713da0f6c04889ed087e0434014852301da04342cc89e3096627aa076c9ed07262794159818303a2109407181190e7a0774076871d05da03bc1f58448823327b41c987b313ca060c15981d10b1a164c611885304760bb41528c03097600ec0a38a9e81c707444f6839313ca140427881e11782038c38e8c030f4a148402488e705ee1ac441540ed83a227b41c980ed13c904365d289ec81db03b445d87a481c7074424987a4812727b41c989e50566060c110809306a613cc6114043920619a408c40298122010c1098799058e00a44f1898b0336269c2cc808281bb2b9c700861b0cae281c5078ddd065a37b411f408381061c84238408d943a37a2021cbd313d2031c01489e300861664041c4710e4a2b6a03cc8ff0875010e104809100f203540214079812222c202cc8ff10f61852021c8b101a22c92014c091008602344f189ed072624b4163857304261e6404180dd13d615242a6847708ea2d9456587b30d860664224859300ba1cf415184710e42298428883fd076a0b2403c893105ee12142448135083a24d4014819f04721f2402c85550556214c23440dd93362982066c50f062502360998d3113da024406e863913d216c4634800b018e010c4968393096e359c4f18c9508d611bc2a6847708ea37a470487b30892169c68d898b08fe3074104808d008627b404880dd08ee11d44c58449072615344968487091e122c49883fb07fe03342c9858d0336217c0f5873d13f21484358837e819b0244021847708ea082422488b0811b37640b585990b261634294847103363664392873d021a038c12581650c222a742c581430cae283c33184fb0616136c30d8e0115ce28bc3d48d77136e04d4066884f05ee01741dd808d11950336021846f125a2984288898b033616342c9859913da1534063839313c626fc3298135019a083a0b5c09108ee11d422488b082cb1a445c941438f66359c4f68ad716ba27d413d8a09184608ec242826d0aa9038e698864511f6038c2c58b37153a2fc4308413588e21c9447f86210cf6117a099c99b008624b42378a60821b132c6138c2281e7165c52140dd808611bc4f5899b125a262c4bd404393da010c2b9802a819b07ac4ac404f87960f341b74043808602444f6843f0c96164c0a183930a9a1ecc50e8de9005616646cc85971c12163418b863918d227a42d8800b018e12dc6b389e3192a14444cd8abd1a62307432c8d1b08fe2fc44c58471021a18440cd87251bb22a742c588fb15ae092c027874f16ae03346bb8655141e03cc4f186690f7223942fa80dc81e703cc4f68391090220242f988e70a3e213a079c66309f60c2c26d861b1c022b9c51787a916ba05ac4fa8bad141204d4404873d01e61422021c09113da10fc3258593028600ac2be8a1d1bd216646cc85971c12163452b831713d2031c25b8d670c72278c64a898b1516066c5fe8dd9038a19ec326874f183a098c5f8861117562a742c5804313da00ac2be854d13d20e4c4f187830d7e1be45278165142e07ac49882ed055e18242248a448087010c68d88dd049604cc0ea8657141e198c27d830b09b6186c7008ae7145e1ea46bb88ff0c4107564f6854d07260752099cd1b075e2d7456b84b31a61010e4f6854d0726102c22182f500ae0dec0218c4f03d6083c03b85010266308a06ec63d0da21a8a066c3d50bbd013e6b380910c7231a44f485b100163254288899b0cb2346c23f8c1d02862fc43088a9d0b1623ec1258d3115ae27b44c5819b157a15f450e8de90a9a36640638393096e278c066804f1aee195450780dd16ba1ea45178ae70d1e13ec18584db0c3638040eacdf71bf20e4424084d5003220242f987a511ce1cd206ec9e9075e2ee406e4143985e30c40f68616809f14444f683930a9a1ecc4f489e30392191c3c186bf0df2293c0b28271142e013c02e81eb033e24c40a381e703ca0bb40c9885303f10436325859713da0c5c2388725131627a40158511133619644ca8abd0b3216342c98a5713c6002406387030f76126c08689e313d2031c4f683170c9616640158511133619644ca80090f76126c2cb870308e21c944c5819b157a15f42c685930c8e050c5ab87ed0ebe24dc4a9893b0bee0b2c2e38125055e11020a1c9e313d2191c0e4851113da0e4c2a687b30afa1afc1d98a4f02ca035406881d5009e07ac0cf8931028e1f42086c14316ae1fb43af893712a61bdc11585f3021220a446d870b021a14620a1c51113da00ac2be89e913c6050c49d891082871c0c0cd89e913da) (ReplayFast.packedGroup 6 0x2252172c9ed0726025420083be859b244c7048ad71b3235dc6f48dd91a4613dc69c8a0f05660a9448a866511020b1450842b997a63042133c9f31412099c15c42c9808a0ab436642b783060ab40aa84f913860972159c1df03b603da155c8e508e217d43988698855327b46b384b70bcd0a964f68d67096e079a099cc55026509c64858471137619bc443836c82671864099423f8b2e08fa136c3e707ba133a131c19f11fa27ac1b1819f015a0dba12fc9ed01620bcc1e2425d855a05542a782090d862df44e4815382a62172127c3330769054e0a985b5094d08fe2378326845713e42a782f50e322f1a107c27d09f907266f48dd904f21ea45178ae70d1e27bc2a781e709f6072418581f90b95081e33a8a3883f30e4424089c9057e137a0fbc9ef0a9e08242cc866913ba0d520f3cdd904f2348c3d48d39145e09a45738ddd0d1e281c27d8d7b061635ac26d83610c3609ec4fb41e58ae6153c4f282ad0412097c566825d0e3227343f78b2109e2141a0e8ca7303a22d6a0f1c2091171022e219808a83ab0bdc04c8897077d07461ca831d01b1064623789e5187a1f5c05984ed02aa153c1048191055a302a0e7cb3d13fe02ea0b9cb7f02e5070e33787fe8377016423c41a185620dda0b9cc5516b60a0413d8b4302e5063e5ae888d050209ec5a18ac081db2dfc4f18b9301d905ce4ff82fa82d72dfc2c44139896e04e44f640d998aa159c2408b6f01b105966ec89ed1aca09e46b5853f1af6283c2a18a2f06ba2b9c503868f1b0e36243f884fb118e181c1824143820209841be888a82730a14510891a826b2d340d2413384e630dc1884119916a081c53840f59b32281a078c39f07420682077c98b0b3503b645682fa81b32e9c5a08394812734bc17289ea806727bc2cc8033012303a40758a50811727b41ce8138810b1a3c2c1403393de08242ad845d0e32063c0c586c30cf9003600689ee805330bc61881f303d207b4127400d8116024401489e50566060c00682c707a2035406886c2801b024c07888df012218e40148c0913ca2e4c07a861109fa325468d847f153a162c46e89e9011624b41598183100e278c0e8846f08d611dc23a8e091bd21124004873d0066291407382cf001a07840ed8c1d170e2ebc4e38d2316e2098406c8d99026602144f489bf01d9021609a84f70b1a14bc38f829f110203bc6ec8a0f08c634c469c80f7010a101c3618935037e02bc5ab835b0cd2286408c413588ee11d422489e503061172099c0d913c6024c46f846313d50466092877e81ef17644f9866306c213ec08185aa81df27944c287f71766043206cc09110dd0036048802913ca022c23b8475089200cc167809308d637a42378e0903060acc0e889e301e2237c31c8c09172603d430884fd192a346c23f8a9d0b16237440380f70e3a003410d808500920c3406c85d914b616343168d991bb20a7c6bb80ef183a2e1c5d789c71a462dc413084f7141e198c27d830b09b6186c7008ae7145e1ea457f8d6511260c0c5d9410d8922122c36540f793ca1c7401d86c281e300a445b40e78a5a14a40d840e383be076c0f081dd0551022e04989e311be0bbc08c80e701e2038c68d8093012205d42cc88df0b2e278c07386850bfa34c464a8639005230244f28b9301ea18442b98a9d0b162b5c27e847f11ba15b46f485610afa0a7c177862d1aee060c15981d11b3216342c988070e3a07740f181f51412040432a808b13d2237c14f8881136a247c4c28231146e1db411680f715b62d5c38386ff0d7e2d52045cdd9141e022c4c681aa811737646bb88df1a36382407a8c1d170e2ebc0458d231a720d840818a2f021904662a7853681df361c6c487e5118e223c0e58bc1131a05ca073c09313c6237c1778135012218e40148c0913ca2e4c07a861109fa32540718d1b08fe00cc1638a9d0b1623740c1873d0126278c0ba859911be0a7c17785970c5a35dc0778d990b1a164c40385611412039c6988ad7020204640248a5b026626340a1844b14ca20ba0a1c09102ea16646cc80930b2e038c46f81190092296c4f1862d1aee164c01489e503061cf42c68561141218e46048b9301ea184427e8c951a3611fc01982c7153a162c46e80e71a622b5c080880705de0a7c09980ef131a279401d82b30306055405b8467105e20dc04281bb038607041c382b715da0da209ac54f0a6d04ce6ec88df1c1203d45d98893111e30746b28d89170e2d7432a8baf01161ea45078d23145e34e44808268823302440ba8593005227940c1873d0b1a1584504863918122e4c07a861109fa32540718d1b08fe00cc1638a9d0b1623740738d3115ae04042b68de90afa0b2c04989e30b32237c17785970c5a35dc15981d11b32201c38e81f50caa30745c38baf0116348c69c8361020628bc1a88a19023226340d5411991be0a7c6cc8e09142204644f4800911be0a7c4408a3714be03dc16a8adb16ae1e0208ccdd9021b09a45738ddd0d1e281c27d8d7b061635ac26d8d650c36224c70081090acd039e2b0857d13c616642cb82c713d20024165809311be0a7c440858d0b2600a44f282b30306240c2fe88c10c561d3449587070d4a1f2c1668aad0e3e18144c4877f039e1774532888f15861c72071c0ef012200a44f28183056607440ba85990b1a164c04989e3160e07dc27c835f007a))) (q (ReplayFast.packedGroup 6 0x2f4c104847f0fb6382404c8769055630241878c5d0fba31cc2c588fb15ae092c32a8a0f03922b041428b41075e1204154408591ca278c33488cf062236646348d6713de153c68d8d3116fe161462a820f04fa2794603830d0bea262c51d8a23061e32540b48bd305ee31743ee847f1c1211c41728c730b163074390836d11f62b5c19d8113049602142e8851c81bb17e441240859ace34c44f5818f010902ee4f6838f0ab62a5409b819e814f239433381550ab6279c14782ad03062a5c417860f13922c042fc86dd0d92026417e884b07de04e41fa857d0f2201a63ca8738809b37dc6fc84d309aa25a40e84027804e08244f74027809a37646f489e31aee02ec4f380dd100e1bec4f7854f142a24b403480271aca199c47580a70fb60264597815508e607e460e8b7f18120cec62a85850c16317430c8d311a3609f43ee813315ae083c31988fb0496058457a8c6913d21da44e48e09115a060c5c9871f014a348c27b8d3902e6040c6b5831b1af6198c00484fb0b7a103445f84dd0d921e9c58c417398aa0d8443c827b134216020b0ce090cce34c44f58c551b32175451c890511ee277c44088830e3e130416289e918d225d45d389890b4216b408d8a591119029e15680dc804f01a44758d1b16fe161462a820f04fa279c05d804d0df628544968c1d0c161f743198c5d13de11dc23a854f01ba201c0aa89e30cce37a469889eb1bb20e4c1ec84bf0a8a27a4634856918e6009c15680dc804f2c044e48099076e0ee404784730ab2019c5928185181207e413381bf00ba0cec3228133174e2b5c080816108a21f5418a80a7004e291a0b0ce090cce36642ea8a390012105c47b82430e3e29642d68989188101a668d8b7f13ce02ec02686fb142a27bc23b854f01ba05544f18d77115a37a44f589ed07b212fc4f4857d0f8e01a415680dc80d32c044e4808f164a05cc3ea88e51602026423989e700ba01a40b088310f2a11620b9cc550b0a30743058c5d13da12dc6b3820f04fa1f743198e09100e34c46ec8d991822302419d813311f6092c32a8a0f054a02945c94161960202640aa82350ab627244f3866703060a044728739027226344ba879708b22bf42fc816108f104e64e4807f00a61fec58f40858452021205ac55b030e13b40aa89eb1392119454286cb0366067c05a82fd06dd037605d89e50f5e07ea05dc04d1a36278c4568de91a6227ac4f38dd916fe161462a820f04fa325423f817302aa201c156889d036231a43358b93042231743ee8c730b1623ec56b80dd13de1bec50a854f1c1224b423a84770f82366433b8881110621cc60e80a5181207e405d8d230286075c09c40dd9a62346c64a8b7f0b0a315413e89e713c622b40b982ad172608443ee858b15ae083c23f88fb113a31a462e8c7313d206c40aa804d1aee37a44f58dd913da359c2ad84b70496063c4e486550f520c6c37d80911c12366412380a503cd02166ec8de913da12dc6bb87a91ace35ac6bd8bed15ce195418d80dd15720e442ec808501b609ec19e80d916c505ce4f189e713ca17d44c5817307f227bc37d8a150a9e24b417d866510e505ce6988d1b192a2dfc2c28c5504fa301c18787dd0b162b5c107847f11f6317402689e5131617d46bb89e3115a37a44f589e71bb227b46b3855b096e092c4f786fb07b212fc1c98e0913d231a42b48c73031e091c04881b111ca0ac4412823b183a132c0b942479bb236642ea88e50012046c47b82ec82e735dc4f684b716fe161462a820f1a3611fc13e8c07061e1f742c588fb1ace092c32a89eb1a622b5c5c982f9031e1ea418d866313ca27a46348613045205cc6b5869517d235ec12387de84770afc153845904760752176c6691bee37e4176896712d211e455f404d93c60c5c026426580c22c92026c9eb13c60c44132830313da0c744f78af708ee0e6c0aa86670a9e279c0348281159a0ab40c1871911ca27a43ed8a4515661f54329809900ba0134418876908b205143ca835a863b279c13289eb13de278c1888303066a27b457b892d06d50c0e4f1826513ca1ebc1818793025d0c0e4f289e304ca1c8c4c5831113da2bc44ba426593c6279c188830304ca278c4f389ef0a9e0c443c982fa862f19a4552426593c6279c18889ed04ca2bc457b89e5125a0c4e47f8313110e2ac2189c8ff15622224439431191fe1752186c9e50f5e199c26f890e850301a42f640ed96fe161462a820f04fa11f4319830f18ba1d4c47d824b1a622b5c6358c73067627ac560818f1a4614fc69c8a0f0cc61ea45178ae71c020a046b58d7b140e37746f68dfd0a821154185831f067a1a541ca80ec850331541b085c5050207a454741739a3634c44f5817316de2db43a18745134229cc3494173972634c40618172827335dc68d8d3113d6046c6c38d890fe204e44638bad061907e647589e71bee07e42418a1f0e1e17e4513430d9582105a181c18313de082422e80e901d62c92132c9ef0a9e1c645668183055a08245e5845d113a00cc165866b13d201e44df865311ca23fc41e85cd13be221c4448ab3037e009c0cb87070bee09940a2847903be28ec38e42fb93ca27bc4ed8a1b08ea11dc3e0812f057e1ebc073412f91d627942fa84590c6e18fc1b6812e845334c458b880d045104be4f2898b025e2dea076cb5b0b7e03b2176c20b133e) (q (ReplayFast.packedGroup 6 0x19449680e705460bc4058899b058e12a41f889e909a6034a0a9c1550a9e27240a98b7483a313e44f6808b05ea2f1a0e4c9ef0412009c4f781c91336153c2cc8bd3074e28b453041c9804e278c48186691215001e28d8007112904be23c8963025d06d65bf8b9302d630020c3c2e304d504be4ae8478811727b417a808a81df047424040bb8b320a02019c02713ce061c4f18bd3006602ec3188241042902ee4f78599041202ec0d880e901d62c9205dc2bf055a04bc4f287eb01dd00ce0c389ef0b32279c013818717a600cc0da899b13de27b41cd854f041202ec51685b6817727944f789ed073608240c182ad10fe141c41785450de215a405d41b5933612b2019c9ef030e16644f68209006627945e9839b0a9e28b4013899b14c103060c18b4508ba0b2c06041b38da62bea05dc42d017506865cf81a4830f009c472846313c505864728462829f266c0a3c98b17f905164f5830910e20dc209bc9e902c60b1c2b7825082570a9c0d04027804e1a240fb89e281db262c25540dd855a060c0da40bf861215b426140ad868a1bba053c9e50f5e07ea042c183064a0174075812a804f009c4f7406998aa301c1878c5d13ca0be411380a6809b0ac427a402781ba0214013804d09f205542a789e313d6279c10482ad03062b342dd8a79123a27443ed89c9056e067c0f0809900ca018402f82f101622dd425180bf015a01a415e8ac50bf6111c1614069952e17e40c182ad041229bc33488e114c624d409c857d0a5215cc07386eb00d1037604289eb004e01344f188eb13ce262c2fa823f04120ab43ed809908b21cc44ba408593ce278c013804d13da13e417a88590a9e055425182eb13d60824156818304561c644e485b513860ca45b4826301d612d2026c0dd009a27944f5802713c6279c11f85990cd20212014c9ed185e30c40f9802903da282c62740dd93d6009c4f280dd13ce08fc60840dd93d6009c1be8d3116fe31546038c95009a16644f3823f13c619a44f682f513ca153c4568de905ca2e4c17c83111aee242c4828d6716fe161462a827d061e0a5c322824b1b3238243ee858b0cd231746ec88e5024a3074176833b055200945f2404d93c619a44f2804d0e461ebc37686fb182101364f1854f02ea08244f2804d13d6009c23b84750cd2279c06e8325074e114450d87c10a8a15a40d88315057e0ac4153842f0b4a0ddc280836f134a0f9402e865f01322a6a06ec9e313ca01344f5802713ce08fc3348085931628e4332897511020db2026c9eb004e0df46988b7f0b0a315413e8c07061e325414b864502ea11dc49689e7047e38243ee858b0412278c3348c5d13ca153c4f68d6705ea21fc1ec80dd04960b946348d9915ba02140268d7681bb0d044f58325047e153c17a80150866297453081470a2210ac21c819e81b7301453040d98ae6053a053cac1081e0092042cdd913da12dc32a8a0f18e6359c6f48d31004a09e43d4811b145e0e441ae80db1572036443c402598aa30e45608b41004901362be854f13da0e4c26089e913d609b447f83e307aa3084627808f18762b241f48887111222ac0df805d162614441b3402793c619a44f389eb004e021402680a713c602d64f7857304062f4c2cc82c70b1a164c09e8a3913be2204441808305be279448b815501c60ab45668a17049e08f411c805706c9029e4f78085004e278c2cc8a6e809b27bc0138599014e31a44f4808511d627bc0138d1b13c634c44f589e716fe161462a820f04fa19a402685d5001228e447b8665061a220440382b9058a3024156830f18ba1f7463986330b2e284460e898913020cec2d68133174e23ec56b8a59028605544f7854f051e0a544e482cc809b36640538d7718d202144f7854f1a36278c6f48d3113d6279c6ec8b7f0b0a3154107827d192a2f4c104847f1c12020c4f28c0902aa201c156830f139231743ee8c730b1623ec56b804d1a62346c64a8b7f0b0a315413e89ef010a2f4c4f1808318120c3c3ee858b15ae083c23f88fb18ba153c10489e502aa0ab44e489e70306201c3348a391c1236644758de913d637644498c1d067630e4691814309ee34e450782b30e3a245406e404d9aca063c1258c1d06762e9c02682291b0e36246b588c70c19029e04289ef004e278c2cc8a6e810b27bc01385990109013662a8ba7045235ac026408593de021410189ed004e278c4f589e7062212d42ea88e50cd227741bc8ae30ae611d4425841d014e0c3460886c9052a0a242c68593159a285c11c81e4814f278c33489ef13ba0c4404289eb13da15cc20e85d5109607a416f820315c60de425b88f7120a35dc47284b51b32155c6b3854f004e346c4568de913ce376462a8b7f192a0b1c2c68593159e25ec0cd8511183a096c1fe80e307e627946038b9301520bb42ba86c301da0174124408593de009c2cc8084809b37a469889eb1bb2195c5078b1d145e2b9c134868f1bba13ec503830b0d56136c30d804d1c0102164f7802714ae279c4f1802713da0c4425a866913de27740428c691b3235dc09b89eb057202d42ea89e90f8e19a447289e7055a060c56680a70fb6263404c879f14221da43cb83ef15fa17e4354871d06b6077c0a240b593de139c52b82ad016904de0aa89ed096e278c33488e51ace27bc68d8de91a6237645bf858518aa083c13e8c95055a) (ReplayFast.packedGroup 6 0x1546f48b7f0b0a3154107847f04fa0c3c3ee858b11ba092c6bb853f18ba279c4038c1d067630e46918d3115ae18645d38229020635ac07080c281db000c4f680270fee261401980ed0b3200ca076c207039a220c121808b0b2e3102070cd771af628bc1a886630a9e13ec18584db0c36380447c8a071b0e36243f8841101d900b600189ed11d600cc013859911ae296c43d88a904ee1a341d140038066009c4f3800313d6165c5b3400393c6009c4c2803301c2247c2cb89730c4e0e4c2a98025027a000c11785730c46114c1fb400381c22dfc2c28c551a36000c64a80f3004e3074305866911ca17f462e8985021203cc01988e50baa19a42fe813d004e038448f85970c4e00940c182ad10be0e4c2a9856d0b7222f442580af0d922264039893f128227a41c985b90ada12f401684b100e229141fb817f0bed04260b58b9300aa37a42ea88ad1b3231a463981b50452346c62a8b7f0b0a009c0198597183a182c62e8025100e30e4691827d0fba162c6988ad7020635dc25b820f08fe23740a18655115a38242c9858d055a0e4c2a981090cb62d240aa8c090bf2272454c80dd0d9203b42b0884a8007278c079896d0a2e03840198025004e000c2cb891f130a25ec4b9862308a61fba001c0330b2e31a44f480f311ca19d42fe8d31115a009c070891f004a201c6cc8393096e35dc2a9898516fe161462a820f04fa346c7048b0901ce310460e8c090516267419d8c5d0fba359c099863311ba092c32a8b93014a348c01b8d390f5228bc1a880030726154c1aa40039bd2015433184fb055a0c2c00184db02e6186c55c8aee821318646bb8c390452348c0818ab90aa103ce2cc803281db28bc1a8866309f60c2c26d861b1c0223e40b8815504ce2d6a073c72912e5038607085990065038618889e2814f12dc58e40659882090a019c03313d6009c37d8b668067029c0198af513d100ce013803313da196c0128985055a2d242fc89e7021a2852019c065004e038411689e30cce261401280a707361c6c53b81890afa1d542a987c70f3e00ca070c0a713ce0cd401240b192ae2ce2038c07113cd029e0328675004a009c4c289e30df608b4149818913da154c1ec84bf13b627a42be87c70f3e00ce01282ad159a1ce40194065804a25f4032408b91d6249449385eb032d0196032802508ba03ac0748b2480e3077c02b81d280d7030459f40658d121bec70488e51b32009c5bf858518aa083c68d8c9508fe009413e8de900aa25f422e89e3172619ac456806b03de162c46e806513da359432d84d90eda092c6048d77014a348c01b8b7101160a1455d8395167a040c6b58d7b00e22e840ba848b0a0d022e01282ad12fa278c22e866b0a9e00cc0ba4065804e029c4ab828501c2154c5bf858518aa083c68d8c9508fe09f401282ad130a247c4be806b03de162c46e89e3115a117433580551bd21bec70488e51b3212fc25b83930e3615f44f48c69128e1c14639808b0a062b046bb89e7183a27ac6988d23036a2b5c130806504520e543d4807102aa35ec4e4884d1ad9029e01282ad12fa278c22e866b0aa600cc5d2406b93c622b45c98b7f18ba08444f3403391ca009401381550fb6122c04c8139163e28ec23c4003804e000c3b4876b0212026417b8906804b029c01289e50bea009c4728a5b13da00cc2358bdc8067346c5bf858518aa083c13e8c07061e1f743198c950b162374013859911ca27942fa8a5b1ace092c4f68a5305ee08cc2a785971c12366462e8de901e60154238891f13d634c460e836d067619bc4678277022635dc34c869f096e0b943958655186230e469180371a721ea451783510cc613ec18584db0c36380447c8ab906c200cc5d686d11729009601389e50bea00944f688eb14b50096012855307262ea2012c0a7004e009447589e50bea296a012c027004a19ac4f289930bea2394339866f04660db40cb86fd139606c44f3402591ca01ac15f802513da279c04881b0804b009c4f285f514a60bdc6cc8d1b16fe161462a820f04fa301c18787dd0c6632542c588dd1ace092c4f6855300aa37a462e8025004e27942fa8a530fe627b42a98027097e0f641c983d50afa27a40ea869f0116251c23c89e2804b35dc1ec84b705ca31a463986fb1c12307419d8025006e1ea40388d7b13c635ac5c988ad02c2017c43c408b915e22ac469406b91ca022c4f389ed14ee15f44f285f50d32026408e80270466264c52980ed00d60bdc3f9810b044a0db455a81a50222043c20f812902622aac301408b93ca17d434c8027046601ac1b68113119d01c6517865706a2198c20a40659a36075c2758395076208a2010c0190041017e62a8c0718d2184c4f489e518562a62019cd1b18aa2dfc603830f18ba0cec61c8d23039d009e4f78209004d00864f480210e2228fc5a940278392279c013803313de278c058808b13ca017c21485910592039c4cd859500e20192073c9ef055a054a045c9e7004e00cc0e489e313de017c4cd84290162153c37d89db176a15a4032807189c2275a032c9e5057a0bac27c808b03a201c403240d392c204ba058c05f0cce279417584f902aa153c4c885fd120627b4478839705ea135c377825f0d922f1c032c1851731017e4f282eb09f205542a7820911ea29e41568183123a09744e487db0232054c030805f033e)))) (q (q (ReplayFast.packedGroup 6 0x70c59680a08017002c016831713c5002e4f1800b16fe161464a802d0006001c01985970b32199404580bf0e8230241878b8d1a3623242c588dd00e2002c5bf8585192a00b400180070066165c2cc8665011602fc3a08c09061e2e3468d88c90b16237406b89bd1bb236642c685930ae623ac496846b1bd2279c60e8807005e038c19d84ef1a462dc413084f7141e278c4f38183058e1ec46ec8d991c1211846988d3901ee20e4288897b131a20ba038cae31aca092c06b89bd1bb23664704857311d6118469889e7183a01c456b880703060b1c017833b1bd213bc3d889f31a4600dc27b8d39141e0d84084408b94321fdc4c2808b039a297c4bd897313ce14444cc81890c460b1c05f8a7b016a035c3f740338066001a005c007001600cc001802d017e03844f380bf01ae1d0416381830b1a164c2cb8a190ae623ac496852f0e3e038c50b824d126a032c13f871d13c617e409280090f6a21043bf89fb135a26e446280d3043d03864de841881970b1c0c183d6817f19a44f1407193ce060c16387b10ae6058c41183090a1a11ac4f18071067202fc25a859c806715cc56589bd169d002e4e08007800e165c37d4007805a000c00389e700220c5c4f1400798d22dfc2c2800313d216c40058d1b192a11fc01680e10e82302418786111826162c46e80cb0b3223ac13b88cf110a27946cc85930b1a286470480331bb2279c60e880706762ebc4e38d2316e2098427b8a0f170637a413b8d991bb231a44f48d1b13c6030c2308009024a2cf46988103145e09a45738ddd0d1e05c427d8b5b06160e0c26d8007112104266bb8dd9020635ac5178d7b0bb609a46fb8df912d2135447740e18cd2278a065c02d01960c5c4f140cb805a032c01980e1019603cc01640e198d22dfc2c2800313d216c40058d1b192a11fc3a08c09061e1844609858b11ba307419d89e513ce201c5d789c71a462dc41308d99137a2b2c2b68de91aee28647048dd911d6278c06184610012049459e81d71a6203840b287b5096e225408d40f3937a038407480eb15650386001874113ca279c0c1845c819719a44f140a193ca032c2fa898b15f100ce4f48bd3005a23ac00186410eda0284019887b043a09dc4ea88a3073615342cc838b114e22940704033800600b4050898514be1fdc0e68a19136a23ac32080f3000600b4050803301ae1fdc475874913ca261452f876d039a28644da86410b32279c0c18b2713c610c4045897b02f6266416a80b5176a024457b8bb70ac215a452581b10916124434e812117220ad42e986d9043e23141c3842d17d503ce1118665133a05dc04586ff12f624dc0be8a3c81c32ea44a340b58fee26d447586411852144c37f8179147a24da050c66913c500b60168597014223944f6844f13be0a7c4f140a193da2bc4016409b858a1efa016c9ed000602d44f287b90bea00b4050857313ca262c1c98599027e1b1404d87c1125a2fdc4b940a191ca03b4472898b0bea2b8c496887302d219a44f1402d816a27942fa80030f7203846bb802d192a279c60e80f313ce02d44f2898b0bea27b41c9802d00061664228854d15ee2ed4048892d0ac215a4472897b10a2288c41389e30a22266c05082f7106a02640ea83bd07a610d432f8387066e01742b840f391ca28ec076810901e61d0c28a89e2821327942fa87b9042e08cc1b640ed8c6a11b205ac0b5000600b407080ed021227b4571892d13c627b44f382c7030612d440181a90c4625ec530898d0a0d04264f38807183a35dc64a80f39ace2dfc2c2860b13da12dc7048a1d1bd2278c6ec8d991a362dfc2c2861109fa11fc609858b11ba092c32a8a0f11ca19a423185391a6203cc4e38baf02d503ce6ec803703ce1ea400c8a2f0ace15ea076c9ed005a279c0c185990122117205ac0ed1bd200b40708c951c12000c05a89ed005a279c0c185990122117205ac22d13c6247c4f3885f11ca36640c18d7713da12d405a8c0901e60b1c41c880281e727b425b8d671a362dfc2c289e7183a182c30884fd08fe201c19d8baf03de162c46e824b0caa01544f48c69138e348c01b87a9145e0d4433184fb0616136c30d8e0111f22ae456380c281db28744f640e181c20c444f140e1805a16644f68af7125a03b44e089e7005a000c4f6839b0b322b2c2be8091033a292c14c89e3059603844f489e30ca621d409188ff099219a40648bce81db03b44f689e701220ab40d840ed93ca262c4b940e18b322bdc23b839b012223940e286350c3e1f5455040b58bea20d4119863506d900b6001802d0022279a019c01113cd00b601989e7005a02ec459403393ca1c8c4c58974805b000c4f189e90f7e1c9c39484c8804b22044894003800627b401289eb005a1664019402d91d6118c4f14025800627b447580270fee35944c2803316fe161462a820f04fa009468d802d1aee03b464a85990b1a164c2cb847f1b32382432d86651812022c187862713ce307462e87dd034e201c19d858b1a62186461c88dd15ae063c691824b0a7e03844f180031aca346c013898513da1fdc475803301da165c2cc86650116189c0d38d31192a2dfc2c28c5504fa196c604830f0fba162c56b802513ce201c62e8c1d067618640c78e091b32164c2c6802d0cd207dc07980b518d10386547805510f2040c6b580e11bd207dc4f140f3804e) (q (ReplayFast.packedGroup 6 0x20d404c827113de000c219839b15a502464f1805b13d227bc4f3800713ca0c440c182130b32024427f405b93de043c2fa87b911ca279c4f480bf0d3202643a080e11316001c1c98213058e000c064819b028e144402d854d15a6306c1a4842a821f279c4f2818313d215cc00383930426000c08780bf13c6107427c80df1216212c364882e821f27a44f589c10966278a084c573151608b4311815b10061a0c25a40df80960e4c2cc85630d8a1f02064c99b0192298205ec4330179032649689ef04262b8a05ec8e704ed01c60b98070810f30fc31240719bb20422036c5991339012e23a83ab05cd011e3348380800f278c4f68697000e19a44f1400793ca000c27c89ef009616646cc858d0b26295c60e8b7f18120cec0b485850c22279c403813309fa32542c5832b13da23846b289e3172622b453785fd04b235dc4f58d3111f60df45f2888d027202f4004804716fe27b46b289e7183a012c4f78a570b3236644f2800309f22e4c4f188ad14de23842fe89eb1a620df46bb8c09067605a42c28611100e04cc27e8c950b160cac47d825917ca223409c80bd00da247c4f688e113de16642fe89eb14de279c4f281830c820b1c2b987b1027a03243ab885f10722774003406d98d2030c5ce8b9b1af6150c0be8a2f06a205cc0fb8de8808f376450780871aee27bc4f389e503062384320804700da37a4038408798d2030c5ce8b9b1af6150c0be8a2f021101c63d48a2f15ce1a3c0a1830b09b6054c50c807080db279c16389e5000613e40c1817b010e0442023c57313ce0b1c0c1882308d60c240b1810f008e0ce40368aae817b3254604833b02d2161430889e5100e04cc2c5825917ca22346bb89ef030627a463582c7017a2e745cd8d7b0a8605f45178351021237640b98de9026e11ac08780468097012c49681748097278c4f782091aca05fc4f68a6f1aee30745bf8c09067605a42c2861113ce2794403813309fa32542c5832b13de062c442818f13d216c46348b8b158218ec32088e1030619a40d487710012000c27c8d99159615b46f4819706fa0ab40aa804b163e030c3de86d3022e053c0d38b5d1bb2037a0cbc17f032d06a64f2800309f2044402281df035d069e4f78acb0ada37a42be89e5000613e40d38b1f0d7a1b4c368811100aa34c44cd8b3e834f124424f8534832f27b433488e10bfa27aa0c7c9ef03fa2bca0c5c17f13da19a44f789e711c2190446989e5000613e40c18b45055a055416582c700962c7c3ad87610a4d05fe4f389e5030627bc1d389ef0b3208245ac8aeb08b905f64f28183140e1fc42068c0e82f7279c3f8840d03ea1024280825a82c3031c4708bd101ee284a0a8c21904362b22076cb9b1af605444f28d7b0a1628bc27c80ed02e5054628582008213161c2c7814302120c2a088cba1168e1b4c0a88b1e80eb23844a48841057e01d2084c4db02a6058425c8de90fc503fe4d8811081cf2614073407f81e603fa029c9e509f2153c0aa807f00a62724084819e81bf283c06f4055829e2d743d48a2f06a22e745cd8d7b140e23e4347814300aa0c120bcc87b13c623fc470866911b105de60e89e30cd222b45c98b7f02062e7454c8c091472220c440887281cf039c62084c880cb261410380e700c905c64f38c1d02e105ce47c868f02860c2c02ac4db00aa054a0b8c807153103962cc818304120ab4137853281bf198c3d48143145e0c14573815309b5016606f80e500b1005e00b818b089905a62c2860b13cd05964f38b4b0d210586701862e82a73804317414f9a4a2dc20a1ce0909f504fe327853e8273092c29f41018202195209ac28303dd04ce5d781ee82630d846b640a383b6028a049c2dd012504be16489e4823b1b4c0dd4069823a01a205dc0bb034504b630f89ee8087010c4f14129836a279a06ec0dd13c90246519809080f301e44f141239802279a090c2d313d50476079862882370f7c4f641198b32078a089c5990445044647489830b9d043e0b1850d03b104364728276821704d44f6410985e212ba04ec5e310c9022e4f38183055a278c484809d011600ca081cc5513ce2dfc2c28c1d0c1631745c9816b00d103de2f4873e81db03b441740f38422279a076c1f5140d03863dc85f511ca03b2069c2f5055a305c1e140cf8cea2adc44385e481971c144df89571336247c4194003800608244f7402f8c8e00ba064c6690ed102d61c9821b060e1b0c18086de81371e3c04d80cf0f1e19d404d80c9186502866bb84b70f5101a6622880700d1022e33586ea8007000c4f74071841621042f888410bf212042b3863d03be2e0434e4051850631ca019c1b313c500be31e86d10ee500b6167859e800f104c2824003800e27ac001802d005e207400889e6805f166437d802f005a001c00185c115962bd42b6803300a2279a019c9eb133620144f4874b159615f43d5832f038e09d411b89ed10b61f64516879b025a25ea017c02d000600444f3402d805a000c019846f0b2e2f3401789ec806700b44f285f500061ee400389eb11ca03b40a7402f93ca1ee42fa88e501da190459680a0805b001c4f5802d0966278a016c599000e27ac4cd802d15ee0244272845c805b27b42cc89e30cd203ca005cd77096e116a003c003001600b4003859915e900b6459801113cd002e01688eb0006190400589e50f72) (ReplayFast.packedGroup 6 0x279c4f28183058e042202ac9e915d20082028c9eb13c601344f48ae9004101364818021000e154c4f482030cd2279c013891f00060f64089895517ce2ab42fe89e50087062408d402193de001c013804316ce27ac4f4820313da1fdc475898513ce247c00189e30cce0a4c02682bd045a263c33082571516310439486230312217c4cc82430ae60b641a08451074e00c4616802101c602ac165819f024e02bc0e580630b921b4c36a883f1352047a026c007004e2794391804c8087278c4f489e7058e001c10189ed11d6009c4c2891f000625144f58669062e217c0cd8bf90ae600c44de80d700420a7c332837511020d341a58873035e2794051858d168900ae517802a806327ac19289e904060362017c51114c1004660e816a800f001c0288011074a278a008c00700222794018805500b61c9c39489e3136e279c4f786750006257c0d68043010a0c9405a802f01bd016e00380510f561c5c4f14055800e014400889ed11c2026c4f14031800e004402889e713d6091401880ce80a301444f28c11000d014600880070cea04344f489ef0176279a027c37b008a2ef2026c98512e90046003801113cd00be4f183d511fe30ec627402b86a201c200ec9eb0b460402003c01d000e278c4f78393005e19a4001895f017a313c1ea802b125a0c4a021c39b13be20f2017c01d13de001c4f189e500b6000c01789eb00520c42017c9ef0726278c47f878f137e19a4001899b100a2d7c4ea809113ce313c0c183d5080629b44438a1d00562c4c05f892d0b52178459d40298b3203aa00ec9ef00b6278c00e85990052010c01780070a9a295c2c68593072619a400189e7131623944d1883501c211840a3813d03361b6404c851115a6253c1ab834f069207ac21589a506de0f2402e83cd079e232c2eb828704fe285c03e807b0a420b82021c0c70cd2238407b8642805f16644f184b313d500a64f188ad1726016c2d88007192a000c5bf89e5181213e456e804313ce00bc560807f18d2057c2b9812f14f200a2017c9e513ce201c001804306fa001c50e8de913c622b45c98b7f0b0a03cc3088c09026a13f464a858b065600742cc8d99096e35dc02d863b009a359c3b8802f029e2d740508a2f06a201c45038d7b17362e742598d30809b278c4568b9316fe16140798611181204d427e8c950b160cac31d89e513ce201c0c1800300860df40038a1d1bd200742cc8d990b1a164c25b8d7700b6002433488e10bfa34c45f28101009a00bc5ce895b014228bc1a8866302860c2c26d815315ce37644f1801d0cd216640928a1911c219044f289e70306000c27c805b0012247c4da87f7130a28f449b8157055a1d9c606402f983a30240178811018501364f286691bee37e42bf896712d225942688479129201d45df8b348087001c4f189e5003a0e4c334800313d6279c4818b5f0306044c069403f93ca060c08b402f93ca279c4038183183a000c27c8c09018631a40af82c70f62141c014c8f5027602a4564401d800e0e4c00e892d0eb10076021857d13c622b45c98b7f0b0a03cc308801d180e04d427e8c950b160cac02d85b1000e15345818c6900a22b0431d8003019203ac6cc8a1d1bd204dc3dc84b71aee19a401f8d670ee2013c4f188ad17262dfc2c280f30c220074603813509fa32542c5832b00b616c4003854d160631a40288ac10c7612dc6bb8d670ee2010c2b085690afa000c06480eb1b3228746f481370f720bd41be8393005e279c60e8d3100aa013417280290185013e6ec8a0f12aa34c413c80a1145e2b9c2c7804e808721fc003401d826e000c06480070a9a0e4c00e8a2d02a206fc0708578803b00746ec89e7100e2dfc5c989e3115a03cc2c28611183a05ac09984fd192a162c195805b0b62001c2a68b0318d22e2c560863b000603240758d99030604546f481370f720df425b8d770cd201842be80ef000613e417a899b02aa2f2c25482cb173e14c402140ef9a622f940808a0f007e359c13c80a1145e2b9c347804e80c321fc003404f82860c2c26d815311ca14e4077403f818e1ee433488e101ee10c40b08949048623543f386a90d66138c23c401d93ce278c02d80070a9a000c0648183022a13e4110813705ea0e4c088887f0eb208242a282ad02aa11745a88569090e0ddc4e1801d01fe21940db803f025a01843778c21068e013a07fc7b901fe1c0c4c3891f001219a447089b5086205843738715114104de00389e513ce000c0c184f907260824156815508ba23d45928c1706b201841e34117855a05541ac80d281d70c942b180e901d602d45284115800e08241c64111930e1ee44f1866900b6266c481803314ce151c399872f0462069423c86a0821f2194258801c8193001c1c980c9125a1d62064c9eb019225544f2402f93c619a448180331336247c59f8115005d0326003800305ea2ddc08780c9000613e400389e300b6279c50e82f50cd227ac4818033133605b40aa80c1034212a2087c0c900b6279c4f180070cd227ac48180331336247c05840c9800e15f443f40b190fe03042b68b3e805f278c33489030066266c1c98003123e151c3ba80b1167e11e401786470b66100c5ec860103fe313a05fc9eb100a266c52a89bf0af2061c4f54091800619240178403189d01ae2cc81e300d5016e472805b000e278c47f80910d2e))) (q (q (ReplayFast.packedGroup 6 0x9f45c989e3115a03cc3ee858b02063074025814f052e18ec00e80551a622e744ad80a11a62000c1be8007004e307433488ad041232542a98a2116da31545bf8a1d1bd200a40988093045a31a4392872100da0f62014c4b71aee000c0058d7b06a201c401480f4803f001c0028027123e000c4f3801f161229e200fc9e713c627b400281cb000629e400f802b805e29ba00fcd7716fe2e4c4f188ad01e616140038c5504fa325414b87dd0b16009c4f38003000a29e4081863b1aca27b402a8d3104f204e4027837d16da007c00d81cb123e00e43d4802b000a279c0018a7900fe013a015cd9902ee2e6c6bd8a0702ba00aa01cc007004e19c44c38669004200246c38d89117e137401c88c30bde1f0c3db8b0d17f9013e00189eb13ce015453c404b93c622b45c98a2116da31545bf8395153230d40944045812a2544174871280872dbc3f74015898a311c00a403f9aee35ec01f8543040100fe6bb8d7b0a8628bc03a8070802b215458b400593de00540028de90006279c01f850d008610ac0258003000a37a401f89e70a1a00542b68043000e0824013891f13c62c243348309009e277c1d683ab072e05140cc810700ba280436780cd0a762d442af8044809f2e0c6f4404b93da154c0398393021d01162a583768087001c013891f12a900fe00a8007004e247c4aa89ea802b27bc00280151bd100c64f282ad0412012c5c18053075a273200ac00713ce27940018209055a060c029400593de00140038027123e2c24002801513c600c447f8270806308240028015006227b42a98c1f000627b421980070aa6009c4f3891f17c20f9c1f189550bf500c6003802713ce0084001802f019601ec4f5402f93c619a447086e700420164003802713ce23fc2cc8209034a04743e180790bde16cc16582bf020a2d14150819d032a00bc160400593de00544f180050621005e4f1866914de001c013891f000617f45568be70086279a002c599002a005c018800513d60e6c001843309d100c6001800513d6005400b800713ca0af42a982090b32307c4f38b45059e19444f5845107ce0dba002c015002e0e6c003855313c627940108653137e009c48f899b019624244f38031007e1f1c33382ff0632293403186d9000a266c001843317c202743648045009e218c03b403f93ce01ac2cc808a806300844f388051336001c013891f0b32218406080e50116290200bc17913d900564f78b7f0b0a001c62a827d1726278c45680f30fba009c48f8015006201445848c950b16040c10782d70c7630741c984b700060df46bb89551a622f940808017180e00fc00389e3004e0054334805b002a01440038027123e000c4aa89e7072610cc1a08a610a2210ac1e4819f012a0f1a02dc22d14721c943908242807f359c13c80a1007e3664517835100c2281c6bd8b9b173a017c54c857316de12d45d1403f8726154c0018433013a0dec01f4017800e009c00a89e3006201444f3891f12fa0ab44aa85530006005c0038027123e25544f38003028202141a080e900b5005e0aa84f900fa270c1b1819f05fa005a01fc007004e279c1c98553123e000c219809d00ae036a00bc4b506dd0056028801500060e4c01f89e6802b00c402889e50112001c4f182ad041219a42a98003011a0bd405c8719002a055427c88f515922b8c00b89cd00fa019c499836307c2088a046c029000502260038945004d00ce003802113c619a448180331336009c48f811310fe15f405889e680a3278c02889ed0106001c013891f00a22c24018807f800e009c4f3800300aa01ee10483a70b3215140258bb516b215a423b848709161f0418a81b1085e04ac51285010a4226940e081b9053901464f68007004e247c028806513da01ec00389e50006279c1a0854f02aa04bc0cf807d841229fa028cd7716fe16140038c5504fa2e4c4f188ad01e61f7464a858b041e0b5c01889ed1aca01ec47d8d311812029413c813913ca000c1be802700a216642c685931b32279c0b88183173a03b2028c00713ca000c4be805108b901ee4f18007004e247c4cd807b018a2764044407b800e2794156820913c619a44818113000601440d889e680eb281c0978b4680b7001c00182ad03062b240aa84f9029a170a018c007004e247c4f58031130e2ab202ac007004e261c48f8aac80a308244f282ad09f223d413287da8063279400389e713d6009c48f8003155a2f9c4c681890dea00c2026cb3310c900c60038027123e27ac5f38189155a260c01089e30cd2240c0198255137a00244cd89e7041200c44eb853d0226088c4418a750842108c5a280e501820b2c5208b3f05b615f44dc83ed107e03e2018c66913d626f40038027123e2ab44f3800313da046c2a98b5f013a118a017c6fd0521008601089ee803b35dc25b801d06fa0402010c9e3004200bc0038027123e039a017c9e3004219a4086800713d2279c1638003004e247c0d189e512aa00bc0184021800e01340138021130e2ffa010c9e9000e080c010857307b602e4001404d804212dc6bb800300a20df400389e916fe161462a827d08fa083c2ab8c6b1726278c45680f30ede09cc1958c951582004431d8123072a053c08080551b3201346988b9d12b60284517835100b601845038d7b1736020c6b34061811a01c202dc02100a2001c4f489e3004e) (ReplayFast.packedGroup 6 0x2004c00f002a00cc0028097004e153c237804b00120e7c224400f8a9e002c23783930095001e00380a713d9003660e816513ca30244f38c1d100e0042001c00d055e010c03787da800327bc00f89290002279c01780030026003c60889e4802727ac4cd897b131601642a789e5007628340aa80210e2627240c286c30069003e005801f0fd624a44f3802f00060aec0128013001e08340c081490a9e1b0c0a5814d02b20dac01a87e9116e25ec17e85111336015c5d9882d0e3a0e240de83690242006202bc8df001500964f3801f0002000c01780250f1a00840c940258016009400f40299aee2d1c3d4401f803e00a400a89ee806b27944c689850fc2207c5e3401f93de279c01782c512ea262c001898513ca016401d8155057600d44c6854f00422f1c36187e10166082400f4035800626344c58034803f007c252405582722a44129404f8006279415d800b016e2f8a01ec00b11be15b42a7846b0a6e0bbc4f1402d8932002a014c00b0d0e220c51c401991be0152005c9ef001627ac00a84b313c5002e4f7801913ce00f4005401b98aa2d0c1688166801727b4001804f00b627942ad800b05ee1e9200cc9e700b627944c589ed0ab6000c04b80190036015c01e84ab00160e2417b83930efa00b4498844501f603f4014403d800600f402e4027855e009a02ec9ed012e0abc01383730d8d016e4f78031000627b4104881280b3000c4c681aa80ab145c48688d080a7127441040518576077c44f402d8b26143c016404f855e00345f94027801a009a026c2af0fa5012e1048a34808f00343074045801a0642021c00d159901060068842807f198c0a1815309b60c2a006c00d000900e64f286c901b900d64f28041035500ae01589e480630034002401d803a279a015c02113ca0bac015401d88ae000c40389e516da2dbc01889ed0ad6025c1e4898b12ea007422b8003006227b42ad8b6d16de0bcc3d289ee803b05bc473801d13dd00c60188457100e2794019c98b12ea1c943908adb13c500c600a89ee803b27b42a983930781005e34286811161005600e800d0a9e16641048015074e28b401889e502aa07c459289e70f1a005c20d4031806200546084031803a21bc4f3401588de16641d38014803b0e9c2cc82090039005e1578016805f0034002402b855e27944e6847a804f081449740218a9e027a00fc08100690076001846f16b1003600689e6802f26344c587d2802b252c4f74011970e0052004c9ef0b2e0abc2ae82090011002e4728a22801303c414d4007963a16bc2a1400593de000c2cb82090df6000e4f78003000a005c4f58325003a278c005801111fe001c3348027123e26ec44488870f120c9413b88e70aa60ca44f188ff0c3a279402289e7044227940c18a79064a002200bc007004e002c4f3891f155a000c5f3895513ca062414689e30cd200445af88ff0c3a00742a9801714f2027200ec9e3001623fc33489d4802323fc0028021000e009c00189ed11c229bc02c887b064a0e644f585ff0196042a005cd77003e12dc5bf89e3115a2e4c0798585000e315413e8005004e00444f2898717fe325414b89e7180e2b7403487dd0b1618ec00e8d670ee2002c60e891f00062ab44f58d3106fa0c9413c8d99014228bc1a88061140e35ec5cd8b9d00be2a6425a8042803b001c4f18005004e00444f2891f000601544f58325003900a60f58076803f278c0038005004e00444f2891f000627b402a89eb064a00764708665053e22043c4401193c600444f3802913d600ac00f8007004e247c58480030726001419483230e26154c4a883250cd2088400e81830011007e008802b000600a44f589e3000e279c0c182ad0442002c1c9800506520c8c389855312a20c94334801f06860d341a583490dde265c1f44009803e0022015c02913ce000c4f589e3000e060c15688e1000a0c94013891f0cca0a7c440878902aa203a014c9e700220e4c003855313c6009c48f8029005e007456f8189005500be008802913c6279c1c985530016060c015c669000e009c48f8003155a2d7c146804c8053278c0038027123e238401480328023001c0028027123e000c4f6802b13d60c94032802b13d634c44f68d65192a279c403800306fa2dfc4f188ad172603cc2c2800718aa09f414b86450fba162c00283251b3223846bb8027123e0044332829f00d222040bb8be504f21e2409f8b9b14f200fc0188de8805727b447089e3000e009c48f82ad005227b44f389e30cd2240c0028113041206c421389e30cd227b447085fc80530904062852a801300245d883e8803f27b42a981e103be077436485771666234421e85a5109500264f68553011e306c37a833f015900164f78009000a00760038027123e000c5848a7913cd00264f18005003e279c004800b000e009c0018a79123e0c4a005cc95000e2e4c4f188ad0206307402584b7000632545bf8585000e315413e80f30fba162c0a782970c7600746bb8d6714f2009c48f895513d634c41be888d173a02845cd800b1af60d4401480611bd2281c08c8d988013000c00289e714f2278c00f81cb0056001c0138003000a29e433888e1130e19a40108009003e072c48f82ad0d6a026450180470daa1b5c0c687f506622a6c4368737135224da015cc070056000c027837d192a2dfc2c2800718aa)) (q (ReplayFast.packedGroup 3 0x545e982af0062153c003800d0922122c5ef86c301060132006c9eb001a2f4c00a89e7010622da006c01517a600042c68593000e279c48f8209005a237c041898514b62794428804902aa000c027800981ba014c01c8495080a0bf4190400197a6000410489e71162034406a8b24800f001c0048044800f002460488f3002a00c462a827d09fa27940aa80050a9e37646cc800b000200f464a8de9003a082401580410006011c68d8d6513ce307414588df08fe060c02887dd0bb2278c5c9858b170e003446e803700aa283c01f8ae7145e001c043801b053e008c43d802880132f4c00489ed002a00ca004c00917a6) (ReplayFast.packedGroup 2 0x27bc0008bd30015000600289e3002a279c0008209002e165c0018083116d000e00a800113ce082400b85970cfe001c33d84c7001a27ac2c68593005a237c041898514b62794428804902aa000c00481aa801b25140034001800200344818112801b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404088008002400000040002000000000000020008000000820000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404088008002400000040002000000000000020008000000820000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404088008002400000040002000000000000020008000000820000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 59, 87, 101, 157, 174, 202, 205, 219, 231, 235, 242, 250] 0x404088008002400000040002000000000000020008000000820000040000000 hsat ?_ (by rfl)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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
    exact (j12.mp hpred)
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
    exact (j9.mp hpred)
