import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x116a2b)) (.fork (leaf 0xe619c31843) (leaf 0x1428d4))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x121812)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x15222414809)) (.fork (leaf 0xee1cc33857) (leaf 0x2b7))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x103e00260)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1de3ac5786f)) (.fork (leaf 0xe21b435865) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xa611421803) (leaf 0xe7dc838e)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3cc5b8b3)) (leaf 0x19e2bc4888f)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x11ee36270)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xdc5b124a)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xbe15c27847)) (leaf 0x2022043f87d)) (.fork (.fork (leaf 0xe615429843) (leaf 0x134838)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e61ec3b873) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xd212422809) (leaf 0xf75e725a)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xbd5732e4)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13e84c)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(conC h 10 (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 23 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 15 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 71 [72, 87, 103] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 31 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 12 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,(up h 64 [63, 62, 128] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 20 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(prev h 3 6 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ca1a432825) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xd45a1246)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xee19c1b827)) (leaf 0xfa1ec3585b)) (.fork (.fork (leaf 0xe214427849) (leaf 0x109e0c264)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xe21bc2782f) (leaf 0x14e86c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x12b826)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xb4561234)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x13b8c6)) (leaf 0x1e234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1d61bc3686b) (leaf 0x149862))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xe2dbe24e)) (leaf 0x17e2bc5588f))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023f44087d)) (leaf 0x19224444809)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11562326a)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x5b036)) (.fork (leaf 0xea1cc2a835) (leaf 0x15587a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xfedf625e)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0xc4d82302)) (leaf 0x17e27c4d81f)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1386694d0)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 10 3 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,(up h 61 [62, 53, 45] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 25 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 1 2 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 14 4 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 68 [72, 100, 4] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 28 7 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 22 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(prev h 5 7 (by decide))⟩,(up h 79 [77, 95, 15] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 38 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d6394718c3)) (.fork (leaf 0x1ca1d432863) (leaf 0x144e82286))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x122894)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xbe15c0f817)) (leaf 0x1ee1dc33857)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x106e06262)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ee3d4798e3)) (.fork (leaf 0xfa1b43282d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xca13422843) (leaf 0x12a824)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ee3cc738e3)) (leaf 0x16224447889)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12363f272)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xe21a433849) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xdf5b736c)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xea1cc2a853)) (leaf 0x12622c41803)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x111e1c268)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x153876))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xfb5ef3dc)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xc157b2f4)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x13f84e)) (leaf 0x1be36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,(up h 59 [51, 43, 123] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 24 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 32 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 13 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,(up h 65 [69, 73, 1] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 27 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 21 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 4 7 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ea394628a5)) (.fork (leaf 0xee1a433827) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xd85a9248)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x7e0ec1b833)) (leaf 0xf61cc2d83b)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x10ce12266)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1de1bc3384f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x12c8a8)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xb8569236)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12ce52278)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1d61bc3584b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1288a0)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x17e2dc578a7)) (leaf 0x15626c45883)) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1378be)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ea1d432855) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1308b0)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xc8589310)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13be70280)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 11 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,(up h 61 [57, 45, 29] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 26 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 2 3 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 35 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 69 [65, 77, 85] (by decide))⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 6 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 39 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e639c728e3)) (.fork (leaf 0xea1b432863) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xce595242)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xbe13c0f80f)) (.fork (leaf 0xfe1dc33857) (leaf 0x2bf))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x105603262)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fe3bc678af)) (.fork (leaf 0xda1ac3282d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xe9dcc252)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3cc6b8d3)) (leaf 0x19e2bc4f88f)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1398c2)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da3ac7186b)) (.fork (leaf 0xf21a433865) (leaf 0x14785e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xdd5b324a)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xbe16c2784b)) (leaf 0x2022043e879)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x110e1a268)) (leaf 0x38c3986b0c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1e61cc31833) (leaf 0x152874))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xf95eb25a)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xbf57723a)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x13466127c)) (leaf 0x1be3746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 8 5 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 24 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 16 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 71 [79, 87, 103] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 12 7 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,(up h 64 [62, 60, 128] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 27 5 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 20 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 4 3 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 37 6 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e63ac71863)) (.fork (leaf 0x390360680ca18822024) (leaf 0x14968b514))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xd65a5348)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1622b41882d)) (leaf 0xfe1ec3583b)) (.fork (.fork (leaf 0xe214427811) (leaf 0x10ae0e41a)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f23d4798b5)) (.fork (leaf 0xfe1bc3582f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xf15db256)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xb6565234)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x12a64d276)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1d61ec3686b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xe3dc037e)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1de33c5788f)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x117e2826c)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2102202402803004)) (.fork (leaf 0xfa1d432855) (leaf 0x185703604))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xffdf825e)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xc6d8623e)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13ae6e280)) (leaf 0x1c237c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 10 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,(up h 61 [63, 53, 29] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 25 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 18 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 1 6 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 34 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 14 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 29 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 22 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 6 4 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 39 5 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ca1b434865) (leaf 0x145e84506))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xd259d338)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xda19416825)) (leaf 0x1021e434839)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1328b4)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e638c69873)) (.fork (leaf 0xe21bc3584f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xca15424845) (leaf 0xeddd4254)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xb255d2b8)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x125e44274)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xe21a432849) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xe0dba24c)) (leaf 0x1de2c4578ab))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xea1cc32863)) (leaf 0x18624c41803)) (.fork (.fork (leaf 0xea1742c855) (leaf 0x11462126a)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x154878))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xfcdf225c)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xc357f23c)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1376674cc)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 9 6 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,(up h 60 [64, 52, 28] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 17 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(prev h 0 5 (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 33 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 13 7 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 65 [73, 97, 1] (by decide))⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 28 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 21 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 5 4 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 38 5 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ee3a473867)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x12581a)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x20230440841)) (leaf 0x1021fc3b83f)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x10de14266)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1e61dc3a873) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xb212423809) (leaf 0xf55e3258)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xba56d236)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12fe5827a)) (leaf 0x1be35c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1de3ac738af)) (.fork (leaf 0x1d61ac3182b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xe6dc6250)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1de3ac578ab)) (leaf 0x19a2344580d)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x11c63126e)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x14620c11803)) (.fork (leaf 0xf21dc33837) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x102dfe260)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xca58d240)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xe619431823) (leaf 0x13de74282)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,(up h 63 [64, 59, 31] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 26 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 19 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 2 7 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 36 4 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 15 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 70 [69, 102, 6] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 30 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 23 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 7 4 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 40 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1c61cc33863) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xcd593242)) (leaf 0x16629451883))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xba1340e80d)) (.fork (leaf 0x1ee1dc39867) (leaf 0x2bb))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x131832)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fe3bc738af)) (.fork (leaf 0xfa1b435865) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1298a2)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de39c678c7)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11fe38270)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x15069928c))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xdcdb224a)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xee19c2b847)) (leaf 0x2022043f861)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x110619268)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1e61ec39863) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xd214424809) (leaf 0xf85e925a)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x11d80a)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x133e6027c)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 8 3 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 31 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 12 6 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,(up h 64 [63, 48, 128] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 27 4 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 20 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 37 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xd55a3246)) (leaf 0x1161a7))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x7e0ec1782b)) (leaf 0xfa1ec2d83b)) (.fork (.fork (leaf 0xc214427811) (leaf 0x10a60d264)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xde1ac3384f) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xf05d9256)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb5563234)) (leaf 0x16a25449815)) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x12964b276)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1d61b435863) (leaf 0x159eac292))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xe35bf24e)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da3345688d)) (leaf 0x19226444809)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x13683c)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x6a054)) (.fork (leaf 0xf21d432835) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0xff5f725e)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x11f88e)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1408d0)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 10 5 (by decide))⟩,(bitC h 18 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,(up h 61 [62, 45, 29] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 25 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 18 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 1 4 (by decide))⟩,(up h 74 [73, 90, 10] (by decide))⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 34 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 14 5 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(inc h 22 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d639471863)) (.fork (leaf 0xea1b434865) (leaf 0x145683504))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xd159b244)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xee15c1b817)) (leaf 0x1021e43b859)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x107607262)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ee3cc718d3)) (.fork (leaf 0xfa1b42682d) (leaf 0x14d86a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xecdd2254)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0xb155b2b4)) (leaf 0x16228448889)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x13a8c4)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xf21a433849) (leaf 0x148860))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xe05b924c)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x20238440861)) (leaf 0x18622c41803)) (.fork (.fork (leaf 0xea15429815) (leaf 0x1358ba)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xfbdf03de)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x11e88c)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x136e6627e)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 9 4 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,(up h 60 [59, 64, 44] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 24 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 17 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(prev h 0 3 (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 13 6 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 65 [69, 97, 1] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 21 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 38 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xde19c31827) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xd95ab248)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1722dc1c837)) (leaf 0x3f03e87a0e81b02e03c)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x10d613266)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x108a0f) (leaf 0x150870))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xf45e1258)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xb956b236)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12de54278)) (leaf 0x1ee35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1d61ec35863) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x10ca17) (leaf 0xe65c5250)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ee39c5b8a7)) (leaf 0x19a2444688b)) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x11b62f26e)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x11620c05803)) (.fork (leaf 0xf21dc39867) (leaf 0x1578fe))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1025fd260)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x120890)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xd619431823) (leaf 0x141852)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 11 6 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,(low h 62 [61, 58, 54, 46, 30, 126] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 26 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 19 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 2 5 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 35 7 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 15 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 70 [69, 72, 102] (by decide))⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 30 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 23 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ca1b432863) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xcf597242)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xea1541a815)) (leaf 0xfe1dc2b837)) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x105e04406)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2023c4778ed)) (.fork (leaf 0xe21b43282d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xca12422843) (leaf 0xeadce252)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3cc728e3)) (leaf 0x19e2bc4780f)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12263d272)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de3ac7186b)) (.fork (leaf 0xd219c32829) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xdedb624c)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1a233c2884f)) (leaf 0x2022043c861)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x11161b268)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xfadee25c)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xc05792f0)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x134e6227c)) (leaf 0x1ba36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 8 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,(up h 59 [63, 43, 27] (by decide))⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 24 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 16 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 71 [87, 103, 7] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 32 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 13 3 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 64 [60, 48, 128] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 27 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 21 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(prev h 4 5 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 37 7 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x124898)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x720dc1a833)) (leaf 0xf61cc3585b)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1338b6)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xfe1bc3384f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xf25dd256)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x11b806)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x13c8c8)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1d61b43582b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xe45c1380)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ee35c5b897)) (leaf 0x13623c45883)) (.fork (.fork (leaf 0xb215c23817) (leaf 0x118e2a26c)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2402803004003004)) (.fork (leaf 0xfa1d42a835) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1005f93f0)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xc758730c)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xce19431823) (leaf 0x13b66f280)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,(up h 61 [57, 53, 45] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 18 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 14 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 69 [71, 65, 77] (by decide))⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 29 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 22 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 6 5 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 39 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d639c718c3)) (.fork (leaf 0xd219422825) (leaf 0x146685508))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x123816)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xea1941a825)) (leaf 0xfa1ec3986b)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x10960b264)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xe21bc3384f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xee5d53a8)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xb355f2bc)) (leaf 0x16625c49883)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x126e46274)) (leaf 0x1c234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xf21a432849) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x12789e)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023c440871)) (leaf 0x13224444809)) (.fork (.fork (leaf 0xb215422815) (leaf 0x114e2226a)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x4e01c)) (.fork (leaf 0xea1cc32855) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x12f82e)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xc3d802fe)) (leaf 0x17e27c4d897)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x137e684ce)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,(up h 61 [62, 57, 53] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 25 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 17 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 0 7 (by decide))⟩,(up h 73 [75, 65, 89] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 33 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 68 [72, 76, 4] (by decide))⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 28 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 5 5 (by decide))⟩,(up h 79 [77, 75, 95] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 38 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee39c53867)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x14685c))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xdbdb024a)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xda19426845)) (leaf 0x1021fc2f83f)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x10e615266)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1e61ec3a873) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xa212422809) (leaf 0x12d82a)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xbc5712e0)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x130e5a27a)) (leaf 0x1ae31c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xe75c7250)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3cc5a8b3)) (leaf 0x15e27c4888f)) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1388c0)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x12222408809)) (.fork (leaf 0xfe1dc39867) (leaf 0x2b3))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1035ff260)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xcb58f240)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13ee76282)) (leaf 0x1fe37c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 12 4 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,(up h 63 [64, 47, 31] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 26 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 3 4 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 36 6 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 15 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 71 [72, 79, 87] (by decide))⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 23 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 7 6 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 40 6 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023846f8dd)) (.fork (leaf 0xe619c31823) (leaf 0x14167b284))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x121892)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x19222424809)) (.fork (leaf 0xee1cc33837) (leaf 0x2b9))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x103e003fe)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xe21b43582d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x129822)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be35c678c7)) (leaf 0x15e27c4788b)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11f637270)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d239c728c9)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xdc5b1360)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xde19c27847)) (leaf 0x2022043f879)) (.fork (.fork (leaf 0xe615429813) (leaf 0x1348b8)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1e61dc39833) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xb214424809) (leaf 0xf7de825a)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xbdd742e6)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13365f27c)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 23 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 71 [69, 79, 87] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 31 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 12 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,(up h 64 [63, 60, 128] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 20 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 3 7 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 37 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e639c718a3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x148689288))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xd4da2246)) (leaf 0x34c3985b0a814e28843026))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x620bc1682b)) (leaf 0xfa1ec3583b)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x109e0c416)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfe1bc35867) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xce12423843) (leaf 0x12b8a6)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xb4d62234)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x128e4a276)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1da3ac728ad)) (.fork (leaf 0xf61b435863) (leaf 0x1498e2))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xe2dbe37a)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023fc4087f)) (leaf 0x15226444809)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x115623444)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x6704e)) (.fork (leaf 0xf21d432855) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xfedf63ea)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x11f80e)) (leaf 0x1be27c4b81f)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x140850)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 10 4 (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,(up h 61 [62, 53, 29] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 25 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 1 3 (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 34 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 14 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 28 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 22 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d6394718a3)) (.fork (leaf 0xca18c22825) (leaf 0x145683286))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xd0d9a244)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x13e25c0f817)) (leaf 0x1ee1dc2b837)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x106e0640a)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ee3d4798d3)) (.fork (leaf 0xda1942682d) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xca15422843) (leaf 0x12a8a4)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0xb0d5a2b2)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x13a844)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xe21a433829) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xdfdb824c)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xee1cc2b853)) (leaf 0x14622c41803)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x111e1c436)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1538f6))) (.fork (.fork (leaf 0xb613425843) (leaf 0xfbdf025c)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x11e80c)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x13f8ce)) (leaf 0x1be36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 9 3 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,(up h 59 [43, 27, 123] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 24 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(prev h 0 2 (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 13 5 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,(up h 65 [69, 81, 1] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 27 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 21 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ea39462865)) (.fork (leaf 0xee1bc33863) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xd8daa248)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xf61cc1d833)) (leaf 0xf61ac2d83b)) (.fork (.fork (leaf 0xae15429843) (leaf 0x10ce12422)) (leaf 0x19a31461845)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xf3de0258)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xb8d6a236)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12d653278)) (leaf 0x1b235c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e23bc758af)) (.fork (leaf 0xf61ac3184b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xe5dc4250)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1de39c578a7)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x11ae2e26e)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ea1d432835) (leaf 0x15787e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x101dfc260)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x120810)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xd619431843) (leaf 0x13be704de)) (leaf 0x1fe37c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 11 5 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,(up h 61 [53, 45, 29] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 26 4 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 19 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 2 4 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 35 6 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 15 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 30 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 23 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 39 7 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ce394718c3)) (.fork (leaf 0xda19431845) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xced96242)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xba1540e815)) (.fork (leaf 0xfe1dc33837) (leaf 0x63e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x105e04262)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1de33c5786f)) (.fork (leaf 0xfa1b43582d) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xea5cd252)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da3ac728e3)) (leaf 0x15e27c4780f)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x121e3c272)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1da3ac5586b)) (.fork (leaf 0xd219c32849) (leaf 0x1478de))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x12689c)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xde1ac2784b)) (leaf 0x2022043e841)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x110e1a432)) (leaf 0x1151c7)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1e61cc29833) (leaf 0x1528f4))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12e8ac)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xbfd782ee)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1346614c0)) (leaf 0x1ba36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 8 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(finish h)⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 24 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 16 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 71 [79, 87, 7] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 32 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,(up h 64 [62, 32, 128] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 27 5 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(prev h 4 4 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 37 6 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1da39471865)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x124818)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1622bc1882f)) (leaf 0xfe1ec2d83b)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x133836)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xde1ac2782f) (leaf 0x14f86e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xf1ddc256)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xb6d66234)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x13c848)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1d61b43584b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xe45c124e)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x17e2dc4f897)) (leaf 0x13623445883)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11862926c)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x610a212422843084)) (.fork (leaf 0xfa1d432835) (leaf 0x15687c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xffdf83ee)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xc758723e)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13ae6e4da)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,(up h 61 [63, 45, 29] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 18 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 1 7 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 14 7 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 29 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 22 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 6 5 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 39 5 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ca1d434865) (leaf 0x146685286))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xd2d9e33a)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x15a29416825)) (leaf 0x3e03c8760e81a02c038)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x108e0a264)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xe21bc3582f) (leaf 0x168eca592))) (.fork (.fork (leaf 0xca15426845) (leaf 0xee5d5254)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xb2d5e2ba)) (leaf 0x13625c49883)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x126645274)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xe21a432829) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x12781e)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xee1cc33863)) (leaf 0x18628c41803)) (.fork (.fork (leaf 0xea1642a845) (leaf 0x114621440)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x87)) (.fork (leaf 0xfa1d439855) (leaf 0x1548f8))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xfcdf23e2)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xc357f2fc)) (leaf 0x1be2844f81f)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x137e6827e)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 9 7 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,(low h 60 [59, 58, 52, 44, 28, 124] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 25 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 17 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 0 6 (by decide))⟩,(up h 73 [75, 77, 65] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 33 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 65 [81, 97, 1] (by decide))⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 28 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 21 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 5 4 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 38 6 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ce38c63867)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x14d693524))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xdb5af24a)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xba15426845)) (leaf 0x1021fc3783f)) (.fork (.fork (leaf 0xb615429843) (leaf 0x10de14426)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xf61d439863) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd212423809) (leaf 0xf5de4258)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xbbd702de)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x13065927a)) (leaf 0x1ee35c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1d61ec3584b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x10210418821) (leaf 0xe6dc638a)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1722dc5a8b3)) (leaf 0x13e2444788b)) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x138840)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x18620c21803)) (.fork (leaf 0xf21dc2b837) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x102dfe3fa)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xcad8e240)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13e675282)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 12 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,(up h 63 [64, 55, 31] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 26 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 19 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 3 3 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 36 5 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 15 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 71 [72, 69, 79] (by decide))⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 23 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(inc h 7 5 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 40 5 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d639c728e3)) (.fork (leaf 0xe61ac31843) (leaf 0x14267d284))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xcdd94242)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0xee1cc2b837) (leaf 0x2bd))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1318b2)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1de39c678af)) (.fork (leaf 0xda1ac3284d) (leaf 0x14c868))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xe95cb252)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be36c6b8d3)) (leaf 0x19e2bc4788b)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x139842)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f23a4738a9)) (.fork (leaf 0xe21a433865) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xdcdb2362)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xa213c2684b)) (leaf 0x2022043f841)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x110619430)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1e61ec39853) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd216424809) (leaf 0xf8dea25a)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x11d88a)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x133e604be)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 8 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 16 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 71 [69, 87, 103] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 12 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,(up h 64 [63, 32, 128] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 27 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 20 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 37 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xd5da4246)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xf61ac1d82b)) (leaf 0xfe1ec3983b)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x10a60d418)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23d4798e5)) (.fork (leaf 0xde1ac3382f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xf0dda256)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xb5d64234)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x129e4c276)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3ac668ad)) (.fork (leaf 0xf61b43584b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xe35bf37c)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1be33c4f88f)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11762726c)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x79072)) (.fork (leaf 0xf21d42a835) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x10c14b) (leaf 0xff5f73ec)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xc658523e)) (leaf 0x1be27c4781f)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x13a66d280)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 10 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,(up h 61 [63, 57, 29] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 25 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 18 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 1 5 (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 34 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 14 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 29 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(prev h 22 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(inc h 6 3 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 39 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e6394718c3)) (.fork (leaf 0xda1a432845) (leaf 0x145e84286))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xd1d9c244)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x14227c1081f)) (leaf 0x1021e43b839)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x10760740c)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ee3cc71873)) (.fork (leaf 0xe21bc35867) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xca13424845) (leaf 0xed5d3254)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xb1d5c2b6)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x125643274)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xf21a433829) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xe05b9370)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xd219c32863)) (leaf 0x14624c41803)) (.fork (.fork (leaf 0xba1642a845) (leaf 0x113e2026a)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x85)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xfc5f13e0)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xc2d7e23c)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x13766727e)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 9 5 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,(up h 60 [59, 64, 28] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 24 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 17 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(prev h 0 4 (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 33 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 13 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,(up h 65 [73, 81, 1] (by decide))⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 28 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 21 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 5 3 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 38 5 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xee1bc33827) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xd9dac248)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x17e2ec1f83b)) (leaf 0x1021fc3b86f)) (.fork (.fork (leaf 0xae15429813) (leaf 0x10d613424)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1508f0))) (.fork (.fork (leaf 0xa212423809) (leaf 0xf4de2258)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xb9d6c236)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x13d8ca)) (leaf 0x1ee37c6b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1d61ac3184b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xe65c5388)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1da3ac568ab)) (leaf 0x19a2b44688b)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x11be3026e)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x12620c09803)) (.fork (leaf 0xf21dc33857) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1025fd3f8)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xc9d8c240)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xe619431843) (leaf 0x1418d2)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 11 7 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,(up h 63 [64, 59, 55] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 26 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 19 5 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 2 6 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 15 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 70 [69, 86, 102] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 30 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 23 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(inc h 7 3 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e63ac728e3)) (.fork (leaf 0xea19431825) (leaf 0x1438d6))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x122814)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x7e0dc0f817)) (leaf 0xee19c2b837)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x106605262)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023c4778d1)) (.fork (leaf 0xe21b42682d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xeb5cf252)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1de3ac738e3)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x122e3e272)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1d21a433865) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xdf5b724c)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xb215c2a853)) (leaf 0x20220430841)) (.fork (.fork (leaf 0xba15429845) (leaf 0x11161b434)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x2023f4768dd)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xfb5ef25c)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xc0d7a2f2)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x134e624c2)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,(up h 59 [51, 43, 27] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 24 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 16 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 32 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 13 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,(up h 64 [48, 32, 128] (by decide))⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(prev h 27 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 21 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 4 6 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 37 7 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ea3b472865)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x14585a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xd7da8248)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0xea1cc1a833)) (leaf 0xf61cc3583b)) (.fork (.fork (leaf 0xc214426849) (leaf 0x10c611266)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xde19c2782f) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x12c828)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xb7d68236)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x12c651278)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1d61ec3786b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x128820)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1be36c4f89b)) (leaf 0x15623c45883)) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x13783e)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x640a813024043084)) (.fork (leaf 0xea1942a835) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x130830)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xc7d8830e)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x13b66f4dc)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 11 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,(up h 61 [57, 53, 29] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 26 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 2 2 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 35 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 69 [71, 65, 85] (by decide))⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 6 6 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 39 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d639c718a3)) (.fork (leaf 0x1ca1a432845) (leaf 0x144858))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x123896)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xde19c17827)) (leaf 0xfa1ec3983b)) (.fork (.fork (leaf 0xc214427849) (leaf 0x10960b414)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xe21bc3382f) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xeedd63aa)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x11a804)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x13b846)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e23b4758cd)) (.fork (leaf 0xf21a432829) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xe25bd24e)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023e440879)) (leaf 0x15224444809)) (.fork (.fork (leaf 0xea1642a815) (leaf 0x114e22442)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x4f01e)) (.fork (leaf 0xea1cc32835) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xfe5f525e)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xc4581300)) (leaf 0x13e26c4b81f)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x13866927e)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,(up h 61 [62, 57, 29] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 25 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 17 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 14 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 68 [72, 84, 4] (by decide))⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 28 6 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 22 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(prev h 5 6 (by decide))⟩,(up h 79 [77, 75, 15] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 38 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ce31c53867)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xdbdb035e)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xea1942a845)) (leaf 0x3f83f87a0ec1b82f03e)) (.fork (.fork (leaf 0xb615429813) (leaf 0x10e615428)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1e61d439863) (leaf 0x151872))) (.fork (.fork (leaf 0xb212422809) (leaf 0x12d8aa)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xbcd722e2)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x13165b27a)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1de3ac678af)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x9611421803) (leaf 0xe75c738c)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x17e2ec5b8b3)) (leaf 0x19e27c4888f)) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x11e635270)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1322240c809)) (.fork (leaf 0xfe1dc39857) (leaf 0x2b5))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1035ff3fc)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xcbd9031e)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x13f677282)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 12 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,(low h 63 [61, 59, 55, 47, 31, 127] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 26 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 3 5 (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 36 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 15 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 71 [72, 79, 103] (by decide))⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 31 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(prev h 23 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 7 7 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 40 7 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x182c3034edb825610e276cc61b0ce53b5e710860b0c7a181a76ac1bb04a93b4e12a8933049d3b461ca83911c313b3e76788f10366067c33a4ecf834606e433a4ecd915a21b44684ecb91ce22a445a8ec29d931b9475e4ec78f0226143c24ec591620d8a761c8a111cd3b0646e808701853afe41088231c2d3af63c8878b1c353aee1f484d89d731f9c3f788f29d6f186c41186069d6b19f44b986769d67140c28286ca9d6303940738e189d5f1e0c4714ead867e0cec70a4eab80fa02fa754c34306823852753c31906363862752ccfb1a15397e72f8b909d47397c5c74ea19cbe2e3274fce5f1715396672c8aba9d3b396455c4e9b9cb22ada74cce5915693a5e72c8ab29c8339045564e959c822aaa749ce4115513a467208aa69d1f39045524e459c8a2a3a746ce4515193a2e7228a8a9d1339145444e879c8a2a1a723ce4714693a167238a329d07391c5184e819c8e28ba729ce53142d39367268a069cff39345024e4f9c9e27e2721ce4f13ed38fe4f48e3f1c86276a73ece3f13ad39ee46d87489cf3236c3114e7791b204ba73ac8d9014139ce46c80549ce3237c04d8e6f87b60362736c7a70fda1f5a735c5d30df939a61a48e149ccf238c2528e6585620c2a731c5fd0bfe23ca730c0db11bd397e5c38e231711397636986d50dae1b6470d879b0f3e23ca72dc8df01b234bc06e4e3980fa01ca71dc825104e385a724c5b9013e2382722ca831c422a12720caa1154638f6310812d11c1392e548891b1525394655e815b157d39665578e291561395e51c8e571caa391c5358e59144e28d45228e5714da292c52a4e5994ba296c50e8913143d395e72b8e591c8e28dc72a8a291ca2286c7268a0d1c9638f47208e451c9238ec71c8d091a0e267271cce39135538ee71d89b89c9339244e14e459c8a2742720ce4113c138f671e89f09c97392c4ff4e599472292272bca4b14b138fe71f89c51c3a271a71fce3f1391391e5158e27145939567298e511431394e7298e551c8e390c71f89eb13da27944ec89db13aa27246e689c69cab393c4fd4e539c9a2822728ce511c9e392c4fe4e519c9a282a727c9f31c4a27d2726ca011c3e280a725ce3d1c8e27ba71ece411c7a277a720ce451c82273a722ce491c8a2702724ce491c96341c682899a9c9738e44d44e499c7626da723ce3d1c86277271ece411c7a2732720ce451c8226fa722ce451c8e341468189989c8f38e44d34e459c7626d2721ce3d1c7e272a71ece411c7a26f2720ce411c86340c68089969c8738e44d24e419c7626ca71fce3d137638fc7208cff19fa264a720ce39134138fe71d89ae9c7b38f471f8d0119fe265271fce39134538f64d88e3b91b226b271cc8d5133d38de0048963001538d60048961001538ce004895f001538c6004895d001538be0048955001538b60048939001538ae0028903000d38a60028901000d389e00288ff000d389600288fd000d388e00088fb0005388600088f90005387e00088f70005387600088f50005386e46d88d711dd386646c88d511d9385e46b88db11d5385646a88d911d1384e467800a9c23223c0054e0f911a002a706c8030015382e3a980069c131d440034e078e9e001a702c74d000d380e31780069c0318b40034dff8c56001a6fec629000d37ee31380069bf318140014df78c06000a6fac5c7000d37ce2e280069be3170c0034def8b82001a6f6c5bf000d37ae2de80069bd316ec0034de78b3e000a6f2c59d0005378e2cd80029bc316640034ddf8b2e001a6eec595000d376e2c980069bb316440034dd78b1e001a6eac5710005374e2b780029ba315b40014dcf8ad6000a6e6c5690005372e00385670009372600385650009371e00385630009371600385610009370e003855f00093706003855d000936fe001855b000136f60018559000136ee0018557000136e60018555000136de0018553000136d60018551000136ce004854f001536c6004854d001536be004854b001536b60048549001536ae0048547001536a600485450015369e00485430015369600485410015368e29e80089b4314ec0044d9f8a7200226cec5370011366e28c80089b33145c0044d978a2a00226cac2c70009364e16280049b230b0c0024d8f858200126c6c2bf0009362e15e80049b130aec0024d87857200126c2c2b70009360e15a80049b030a1c0004d7f850a00026bec283000135ee14080009af309fc0004d7784f600226bac279001135ce13b80089ae305140024d6f828600126b6c141000935ae09f80049ad304f40024d67827600126b2c1390009358e09b80049ac304d40024d5f826600126aec1030001356e08080009ab303fc0004d57816e00126aac0b50009354e05980049aa302c40024d4f815e00126a6c0ad0009352e05580049a9302a40024d47814e00126a2c0a50009350e03880009a8301bc0004d3f80d6001269ec069000934ee03380049a7301940024d3780c6001269ac061000934ce02f80049a6301740024d2f80b60012696c059000934ae01580009a5300a40004d27804e0002692c0250001348e0028023000d34860028021000d347e002801f000d3476002801d000d346e002801b000d34660028019000d345e00080170005345600080150005344e00080130005344600080110005343e000800f00053436000800d0005) (ReplayFast.packedGroup 6 0x38742c38572a0eb21e44285019a032279a795cf2b199d41ce7958ccc9c9b3934533500fa01e284a800d001144141c60e29066a0df32ac2588caca0db07b448e81f0a0d712b424e88f0a0d32f8c18e8be4a0cf387c19f8ffea0cb2d0436d8b42a0c71fc446f50618d1606dc70d905f9c56386282ecb71205e2dba82dcb4d169e2d045a18b35126a2cb282ccbe30f262f9282bc6c511c1415605f88dca0a70ac4221505182561102827c29b11c941361dc83c71dea1f62825c53104ad412645688a911e5411e2d288e511ba0ee405f504591ce3c5447988a9113d410e43f8850a0830a6c2778424a07f0a5c2258428a07b23740628905018540ee470809b0a1e402a81cc15904a540de47085b71dbd40d6255814f08fd40ce2bb8764a06318f43208e16a05f099c13788e10e4e237a816c1dd03b63852815c5b70bd13d067a088e6a053187c339502782b20932812c39b11c9408e18888e2a043193c3288e16a03f12bc7ec4e3f9c3a15ca72bc64b0c8a385a742c4491e01391e47086170daa1b2278fcf1f11c1391646f8e6112220382720c861102a3f8272cc393071e23c2725cbe3065a2f9280dd01b1c9639647208e8d153e39147238a391d0a29045258a529c8f292c7238a5514d2395c5404e4b9ca22b2280dcadb15b2406c7258acaa0373a3454d8e951d3a393e7288ac69d1b3a347278e4d14d2406c7238a569c9f29fc7268a6514b6297453e8a71122e29ba726d01b1496294a80ece831479406e7418e8514853a0e741901b203a393472790191c7d40768078a14a03740045115019a032237c4f2858b13c540664f18f9d13c9405e5bd8e2d16f940565d58e2b1759404e80988df18960f84624501398923d246254e53994221a4651501199d638d46764e5599e638dc67a4e479d0a291c72390011caa289a742ce852022403c7295011a0022892807ca0f11ba0224508500d97420acc5cf500b841e2382804c3e71dc1401e470861f0e2e1b32802c8e71e26400e77a889aa00328747248a1e9def238430f87171ded3ffe03f80729ffb239c45088a30f5e3c4a7fdc3f3052610ba7fcc8e7115e1a544504ff785560b641444ff58dae1b5475e4ff39c460b4c14882889fe31894400874a9fdf218442b4df587d2113c21e4df391c2237c2d585eb1be61b2a6f0c6771bf6378470d4def91be37bc6fa85ea9fdb3fa43738f069fd706e44784dfb8ce637ec33b4fe98dd21bb475e4fe7812638627f2c1b702f939a61a28e689fc7085c4704fe190a625e442d4fdf89a6239a7eec8df0ba61c6c2f44fdb91ce230440d889a9b0f0e046c383869fb30ac421c4fd79022204c70b4fd5809a0c2a7e9c90d03dd3f4610d811103e13f3e273821f03d93f36094820e9f9706fc0394fc989120fcc2124fc787d6109c7e2c44b089a38627e1c483091623c27e0c8e306220c544848f4911bd3efe3cc87a31c3537ae46f85ed1bd617a27decd631ae210fa7ddc24d04ae24dc37e4fb989ba0fc426c4fb7843a38627dac087017d3ece1f788509f6321844294faf82263c027d6c44d022610aa7d5c2691f53052c7694fa78562238a7d2c2a908963e8e221891f08793e86714844d022606bc0a34f3b866a3cea7cfc7e90fe623ca7cec0530b1a238a793c5071e4d3e6e3d885d50fad3e666b08e189deb1ec477a4f97805e23727cac7af0fb13cae79588e49f2733442888cd29f231f1c3e18e1a9f1f20944294f8d8e6613bc1b14f8b9e1e226a7c4c81f103a385a7c3cebd0ecd3e1618788e29edf1fdc7b74f8395ea2c2a7c0cb4104422d0a7bfc7f50fbd3df62d586ca9ef7259c2f94f7981be237a6fccdf911c13dde3a388871df93d0e1f48f429eeb238438f85b10d4e3c627b9c6190d893c5645c8f149ee3237c13480e09edf1ca44694f6d996a38c465b4f6b9bd237c42fa4f69926209327b3cc1f072e30827b2c8df04e203827b1c0e111bd3d8638f87231cc13d7e19a84d09c93027472488de9ebb2ffc6054f5b8c7221fc42a4f5998aa38bc62b4f5790fe21727a5ccd51e953d5646f826901b53d4e1fd84cc9ea3254426a4f4f8d9e23827a6c3f1099d3c8e7918cde9e973c8c66e4f339e6623927a4c7ff07ba238a7a3c6330c363b727a2c8bb116a23ca7a1c4dd09ad3d0626b892f09993cfe3b987669e7b22ec38e88d29e333c644704f3b89ba134279cc6970c0d3cde27084d29e2f232c78b4f35896a04c2799c367127e0da2798c87f10a93cb67188f2c9e5f321c2278c889e5b12042238497096d3cae66484f119953ca63c389690f093c9e0e084d89e4b1f144794f2399b238cc66d4f218f5e1cbc3964f1f8e3e3c6278ec7590f013c6e75f889a9e33230c78bc61f0d893c3e3d68f0e9e2b22fc4794f138d4e1a9470b4ee79c7a08047734df79036216a6fccdf91bee1b3a788c63910b93c3e3d58e169e1b238436789810d8d3c2e3fa87da9e13071c1264f078f1a1e3c4794ee79dce2382782c8b7117a23ca781c73f0efd3c06214893f08553bfe09584a703353bf63bf88e29df710fc4a284409df31e9c3f687dc9def238435188c30d893bd63d78e169de7219c31c887f10a93bc64718eef12860c3a777c31311c53bb635188e69dd738cc28d4ee984d20952773c6a31dbd3b9626888e69dc70b441658e149dc310942168d6b0896386276fc8e1118a1b1276ece210d36)) (q (ReplayFast.packedGroup 6 0x4636085817ea317172c84b5189878e23928c3c2e105c638528c2c8dd007e1f948649183810e23928c0c8171032385a8bfcf070dba3af28bec23903d13b3622484f7088538d63f18e350e163b328bdc8dd2196242c86351798a1e04a421c51779c323f1408e843ea2eb23740799173810643aa8b8cc6f18f940566328c41202945be6118c30a2db300c60a516b980630428b4cbe717f1459e5e18bd4a02f2f0c5ec4e9f9d3e405a8b2cb4516ad458e5a28b5aa2c339fc598515f963a2cc2898cb1d166d3a1e7438b0a9ca339445734f2b959e2b9a808ce5115c1390e5678ae0a03339f480c8b469cfb39fc73e8b329cff39fc7218b1e9cff3a1c73f8b0c9c73388c47187410f0e1d5c3964e879d1e3a1c57b4e8f9ca23a3c5714d139c3e344c7548e389ca33a5c7288ad09ca7387c03e81d100e5418634381af20c13ce6321880d1c42186c3078f389dcf39248178ee6a00309d402b4e8d9d1a29848008e5314ed3a5e7468e972022298a896d12d1e553db67b69130a2bb44b4898515b9906324a8accc851921455e6418c90a2ab31ac63b515398d631d28a8cc391d21453e60d8c2ca29b3074615514b983630aa8a4cbff1819451e5ef8bf0a28b2f845f8514397c22fca8a0ce931799397e5b08e5ea27f2d8c72f513d967e2d4289dcb3d16a144e659f8b52a26f2c5c594501ba0362c0a741d01b16013a367468e83147d3a3651d8a509d4b338c7524e8b99c23a9274acce319cd3a766708ce6a26b44d45754e4fa26a2ba280dd13520362bb274cce9915a544d689a8e4f1d3a3a547458e8d153944d674c8ad6a2673a6456a4ea599ca3a92791ccd71e453cae6638f2aa26333147955073998641ca897ccc120e53db664f8f6ca25b32747b6500f9936403a809cc99201d3a2664b8e889d23311c748500d988a40327accc431eb2404c6274f599eb2316a749cb9d1d253a6e5cd8e9aa0bb2e6482e5017972e405a72fcb6d1cbd3a8e5b58ea29d432da47504e9f96ce3a7a80ccb2f1cfb2c6c721cb091cff2bcc743cadf1d1f39445664e9794ea4002728ce531ca23a5c7478a9514e63a1a728ce511581394e52f901194762932740c9d51d0139564e98e809d4b3a9472a901119e1395672a8cf89d4b3a94729901119dd394e72a8cf69edb3db46598e5319513db67b68cbca01f403c6588e53194d403e7b68cba9d133a246578e5319493a267b68cb89d233a448098c529d233d6462f500da01a404c628500d9eb2317280ad0152026313280acf5918b13a4e7499015201a2ea280ad01517693a4e5db8bbe9d373a6c749900d174d3a4e80a8bb29d372edc5de505da0ba3a6c8068ba49d3740545d8505d976e2eea80bd01720ba40345d1505da02a2eba80bcbb71771397e72f901720ba2de280bd01717093a8e7518e9b20ba2dda74dd01717053a867508e9b20ba2dd274dd01717013a7e74f8e9b20ba2dca74dd01716fd3a6674c8e9b1d162a647494e999ca22b12800d0011d323a447448a96a00339445614e819d0240048078e7f1c8639f480c4e7b807e23727f8c8190c1e1a6c85d4f499e920f8446f4e799c7a20fc1598e791fe239ea895ce230e821cb2894c1590499449e70f807b00e5413e45788b1209e10b2892c50120a53fde7118ff6a24738841f6810d02093f4670f809500e53f4e10d81111fa63f4279dc8e7066a137479d893309ad448679d88e69fcb00ec7f2511f90f2220443f8fa70885447670f809900e53f2e70f8fca9f5f11347d7511b9c3e01f419b8072a23338840af81270209445e71b88d29edf38dc7b74f779eee238a790ce231e413c7678e88e29e7b38dc79e511591ce22bc40b889c9d6f388475b5113870e25141c44fff9c3e025c19b81c51ffd44466a38d550709443e1c58911070944363ec896f0fb9442e126892504a14426714844d024206740898146a20f1ca471b88890ffa234a882c8e709ae24cc2684f4790463d1a794cf2911c5440e71380b8a203135447350ff899a239a87ec4d711cd43ee36688e0a1f31b2447050f78d96238287ac6c711c138b6716872aa1e70d8c47250f19c461cb2719ce33119943be3bf88e2a1db38d429a50eb81862372874ce270b9139de71e8e769ceb392473a50e79c460a22872ce2f10093b1e76388e2a1c71e1c47150e18f02238a86fce21020943761b088e4a1b70d9447250d986ce239286bc36b11c9435671783e4a1a70da447250d19c5218c2867ce1f00e5433605e88dca197031446e50c9817e2372863c0c111b9431670e802ca18738ac16450c19c52051a85fce31096d42f6712806ca177388430350b98426238285bc21111c142d6716827ca167085447050b1861a238a857ce3511a142b618a88e2a1570c2c47150a99142239a853ce3711a5429644d88e6a147228c47350a1913e239a84fc89d11cd427606c88dea137133c47350998bde237a84bce1f0b4142562f988dea12717a446f50918be2237a847c5eb11bd42362f688dea11738dc29f501d88a211544784e4d91c21b547864e8b9d16393453c8a7b14e229bc52588dd01da296c5308a4f14724072726ce4d1496293c51c901ca11306ec843c26304ad3e4660f8f911841421616c82df1c29420e287812b203d420646f82710096036283fcaef0d0a2bc283ec3f51c2941ee71b85290a7d3bfe69f8d331dfd41e606e88dea0ef) (ReplayFast.packedGroup 6 0x2a4408c8a92a0df41bc471887f1959395672a88dca4cf499c4725263a4c623729abcce91d494d562e685b1212d4d4e134926aa6a3351c6a290eaa69f055c980534d91ce230c40d8ec2a69705649a4c4a508fd4d1e47187f525e94d162e8858323c14d0e75e8fbf1de14d0646e803121914cfe83f8acaa67b0ac499dc4a508714ce60188489266f045c0bf53358c2a1a1c33d533382ae3732998c0431f2e43127a1c8e70a023d0a997c4b3094e2152996c3bf078a23c28d7c19d235d4cae1e483b0a6531f941dc910ca64f237c2e685b121294c9646e91dd24e54c8e95891f51c314c8672485b707094c7e461881b11494c7670b8e5726314c6e7a487f107154c662e885831c7d4c5e25984a710b54c561548391221d4c4e397873721e14c4653880ed14dd4c3e46e844d08963f147588f9722f54c36025804f11be1fd4471530b87720ec2984c2b107a20e2a983c8df260b17342e88e16a607385c7c4861d1dad489691288e0a60301346e652ff901e229297ec87f21dd4bee47387a725f1373601890c49b9f373c6e69092a5f3239c46290a0a5ef2314288838aa45723842d5922aa5eb238c43f85891cae478a979c4a708fd4a8e43092a2a50f22fc94352f190ce3c42977c84f21494bb64348766a5d30a4c97452eb91c621fc2c490eea5d30ab487352e7806a4312972cfc51df54b8e0468de0a5c317e42fb88f2a5bf05641274eeb89ee3baa96ec67f0c2a19f296dcd6f1c314b6647088c32415497692e876ca5af0c8c70c52d58a061362969c0951ca54b4607c8fc4a59f19fc70d4de9810e4a5a6f8cdf11bd2423a966cc7b19154b2e090844d1df54b2691f84f708894b1e91f92c589c63baa961c4e921d94b066098c249efb238475e8ff51ef94afe2d890569d1b292c74652bd8106466a95dc03f21913a0616a82d324e5395672a803f1d014ae65e28bd6a56f052c95552b5a1d643248888d351c314ace8758d3521914ac64728083072a3cca957caef034a2bc2956cc1f07323082955ce19233600dc8fb523191c61e4491852a9887a250c22052a798e231ea952c6e31c354a8e434928aa5432bbc3458af0a53f144428090a0a53b2c645904dff91c2185433d8dff1e9d4a0694088e0a537238430a90fb1bfe19ea94cc03123ed4a5e08b81eaa52b137c26c52939ef2361c758529181ce237a92fd03124bd4a3e0c991f6a51b2d043718b42a517045c2155289807e47da6fed0f71bfa415a943c87b222d4a164338852a5070abc21c52818c2a393293fc25d04da48fa93ec4f7089210f293dd0b7088211247e28447044623c293cc2dd05ae385293bc1cf03a2385293ac25d049d49ce0e181c51c2949c60479102a4df238c87089831d5d49b62bf90e0a4d7052c1274f5b90ce3d6a934caef0d0e2bc2921cc791e5e455c63f8c8d2485499e5c9829d172949961498e14a4c730f48c48c3ea47f112491f52619d62431a92fc6092175376630f88792052376433d524f8da6493a92ec9650ed5496e4718f4907aa438492cc58911bd495e7249250a417238436a920aa4ab29c453780f301f23862929d0bb1c2d494646f82692139493e36c88f2a49b305c6134de180ea433a6edcc27186937166e28dc11bb637828dac04f2369492e4718ebd1c361ce48715249a062214a918d23111c5491e6398c7f1919491613485b711bd40968128e18a48745748098f23225e3a747a58e8aa48321f4853523f888e23c291ec6d71c3548ee13588f0a473098c46f523790ce18e443c8854a46b18cc31b8e16a4672c8459a5231a45e260c471858110fe3aba917c8e30b0221fc870522d8eaa3ca2915c6d721ed48a62bb8e16a44f111c24f8440a44b1b5c2d790f6a44715d471f522191c2185436a90faa43f239c0e3921d89c2426a90dc489206948662d99096a42f1934126521584b63b4a909c8df04c642728e7d1cf11c1484670b91ed1c7d483e47090fb21ee18542d58ebca41b140428890a4a417185c87d520988720e0471e8e491e19481e0e99190a40b392404b9092a4070acc3dd8380a40321c48ffc85f10b547f638191fb8c6a1bf28fcc8dd006e03e486351bf89ba46fa8fbc1811232061a8fac8e505320e4486b51f39c9203348494f4191ce141c7a0517f9d7a1b7c8bf51f181fa03ec47851ef910e40a27f1c8e10436047c7f151ed8c8e190c70b51eb82aa38527c6cf8d11c947a6724809b2125479e1ea83b0a3cb098412b51e3a1de43847028de0a3c315dc71f51df87da0fac70a51dd80623ed28edc829080a239a8ecc12721bd463e1a4918ea3af192443f8850a3ab386c75e873b21c5474e39890f0a3a31c0c31f86fca39f16ac36b8f4f12ea43da8e6c4f109ba42828e5c5070a2642928e4c843108a386a8e3c8af213d4716398912aa38712fc8df4fe391c242cc48a8fe2a38313848dfc4f1213d41f61f9907c9f6b3ed446e51bd91ca469c8cd80831e6546ee01b8fc4a373045c249829b2082255c21151b7851e439a8dac031029a43128d9c2af21cd3d0e7a188e6a363469c76891af822606128d6c71911c146ae0ec81d71c2946a614990e6a34f06740d08ed0a34b049486f51a38806100470a51a18926045c8cfc17d124605fa8cec187233706740d08e18a333021c879519787aa0ec28cac63f10ce214a8c9c4dd09b14646130814b04ad463e04c807b1f95))) (q (q (ReplayFast.packedGroup 6 0x186434894b8a98738ec85254c19a3e346476854bf8d2a4be2a5ec619297152ee8ef92e91c2952e630790baa96f206c47354b58e7a376470d52d583a64b52a59d3031c2d52c61fb83f91c2952be46f804b1ee152b61eb83b0a60736ec6db8691260552ae46f9079120e3de2931d26322a552a60a68dcca9235244a4a88f0a94f3a3c7438f83255e2b72a52c8df20f224247b154a39a8a35240f6503d91ba020481e4f59984a4ebe9d78c331eb13d5646f80511ea952861be8c0ea93f35446ab81eca93b35346a981eca59f1a0c967549b8d421a7c70b54999a42347c92a88dca92f1fd43eb4ddb982e376c806549597c64d6c5f2549397a61de45e8549197ca2f8c193948fa0b2238aa46cbe3129a2f929adc7930656238a8b7d16f26b5522e1ba8c0ea9130cd44725487866a2392880c8e72136254c880548591c6520e3fa94818b124382a3fc5d70baa3e22a3ec8df0fea424aa3dc64f103e2142a3cc86910b551de87b897121f151d62268123255151ce46f826320f151c60a981571c2951be43c946d9cae2142a35d23f01e203dc7e2546991324432a33cd911c3151960f58d4f03dd518e4708b2b20ca2cd45a45461894e10fc4a2942ca48f13bc04381f29d2f23745258e96a6af45045ae91471d463d7474d914b1792498c5ed915317da455c5fe915d180e3c8c60b9357184e3d2c61a912f201a404c9d69246a8bf1f9447288dd27ba020c01890eb1aaa3ccc6bf8d431c29517601b81a10311516e71d90f0a22f1ca488b52719d6249c27dbc21b1f6d433646e803d2199516627084d89b1310e46c48440a8af23741dc91dd11b9515633f86150cf53c5e78b88e0a8a71e943d48e16a8a31ea42da9096a89f13bc14c9008a89b03a4075901d1d61512e2e99446a0b72d3c82d8b2b1669512619a85071f71511e3d387f10fad51160dd8fcea887238c81189411f0951061558333235146ce1fe91b2a87f431470a543d8c6e41da7e6c8e10a1e3f329cbcb41272e2d0a8c1d18311b950ee69c8d3d219950e60d881b511e150de04b90cea86b4eb463954338562443a857c70510d642baa11d413284550c649d90d8a85f129c21c542d894e1102a15c5d70baa385aa14c8e505325062a13c08711c947660b091d8a84b1f9486c54239c92425aa10c6a3283f2314452541d8566443aa0dc38712820e12a0cc8e521ae242c86d541785323862a0ac7e50fb1504e04488dca823392404d8ef6a81f043c0f5540d8e8643c2a05c8af1149502640b91d2a80b1d0ca025407821607aaa02c7450871500e0d881b51cb1500643c92f0a7ff219c42e53fd90ce1d929fdc7e521e54fe670b8ebf0e8643c29fbd02f21f54fd64719023215a3f0448487d70ba6237a9f9c809118222929f8cd3b1a6a060a948c5d325222372790c7351e414fbe08c8182a7db1c0c0c053eb823a055486f53e99cc2351c84e53e78bae3bd29f2d3df1cb6361c70c53e38b9a48629f0c8c321494f7e46f80e5012241e29eed0c91a9a431a9edc53325bd4f6619883d126154f5e5778af1035e06dc70c53d581360e029e9c17f1ace06029e8c0d10192444a848c8df211a25ac84853cf83d635a40f653cd9c7a187c21e53cb8b1242329e4c0e901d623c29e3c11d21bd4f166ca8e18a7871c6c8fe53c18132446a7a6c8e709ba3d329dfcc7922ae45747918c7f191a404c8978f4b26ad4ef66a98d4d03d14eee08b93b9806a4ede0ab817e9e37239c4618f1aa76b0ee41e387dc9d2f3a3474b931114b54066472901921b94ece4728087270a13bc80cc94f21e544ce27090f2a02b1fd42e987d6a2a31f947a4839d0fb9490e9d590f0a0df41bc921512da0de44b2931d26322a14d6e9ad926320293a268378e889eb3498c7ac5359a6b244ca74fd2671d3d4176933905c9cab4d6472a901916b53a6e9338e9aa283499c8a04e4fa6b2393a74cd3591d31394672a93591ca144d69ac9134a2c34d6472a91609cfb4d6472a8e7ca02339549ac9010a76339549ac901916ad3a1e9ac8e551d0d3a3e9ac8e551d1d3a5e9ac8e551d2d3a369ac8e551d1939fe9ac8e551cfe2cda89bce83226d4576837915c9edb41bc7b6500fa0de403a809d06f202545569ad9154a2a74d6c8a9500da4c64032748d26318763a429d7d35b18cd4eb69ad8c68a7570a7447253a991ba039c01b90caa74f04a486f53a584c63b529d1c46d10d221529d0c5cd0f621f5a9cfce191f8a0a642134d3782fe34dc0c2539d82be058c70a539b82ce05a470a50438c9a410a9cccf8116994e5e37786eb1c354e567a487f50fe2238c1588380a727237c1ed90791cc2025c0268e14a72305640bf538f8e36192437e51a1807a46829c6c8e506623b44799538b806643229c4c8e30b12221c8775387968208e45a1538591ca021c27790dca707239c35188c521494e0635188e0a6ff2384461861f21f54df647283b91e654dee1318250a6f3203c851537782b209529bac7ed0fbd4dce04388e4a6df045c9b7537191ba00f41e18fb49bd313bc6f4536f807a124c0c4536d8d2a1a6447081d504c209529b5d06917ae2f045e25369a1ea25ec82b53678e321a8495f5365a0422142924c86724914d8e2d590f8a6c3427c35e90a2a6bf0f441988380a6bb3d243fa90aaa037218442d4e83a6b23a0c80d92af15b9406e727901aa6b731848ed8c62a6b3) (ReplayFast.packedGroup 6 0x38a47d788e12a9a0fa438f95d5211e07246a083d524064292a41c8e50b121fd443487af104a388c43f910d11ba00dc01888610eb21d7c78e878922561cd4a418d1f1a4245cc8ba935125623ac419b908f1c2a40bc38f8fcca9070acc46e88e51f8a574c19b807d21d63ccc7688e292b7a3ebcaa683e92baa07246a090a5241a480c183843aabc323942c487f5104a3f84434887f2a6e410c3d78e232bc2520c47255e1a21a23740c090c927ba05fc9e9917b1a7601f470c8f1d054e04347e282991c2a3b4486182fd05ea4312aefce3d087557762c4882510fe1e243ab90f0abb7144428090a2abb3347c68c88e501064e32aebc7890eae43c27e6cfcd039e2382aeac255286e40bc84755d39c2a0434ae555d18a1e024c1c25483904a3f84434887f2a6e410c46e95cd21924f7403e87af1b7236f443f817f03024f4c69d8e19021a3f1414c94830eae552ca2d82b30722430aa41ce2329060a9c93c943f05fa3b4486155cfa2561d043ab8788ab9b237471195b321d6431c8b9807d00623854a3c8861021a572e8ef8fc51e0157266dd882728d9571e19995c58542439aae1c87f1cae2172ae0c81b10ee216aadfc387070a3d2415990e2ab7b35846af8184a57b435c86c8295257956ee15891251aca10e2adcc8e30fea478aadbc1c7049956d626d90eca8e7026ca3955b391ba00dc8bd55b18c323fc2a36c87f28d956be19c88e4a6af2d94593913d1672397c94e9356a83f1e9ca0f55ad8716352c1c055ab8a02144485455a9876a0cc41d855a79dea3884a2055a586620ce43ec55a391be014492855a1822e49cc03f81eaab3f239c3d390a4ab3b36fc6dd85892a4952e640994b8ab3707341a68097224d566608a844d08554a765a6905b20ca4a72acbc8df00a239129fbc24f1ed24fdaacac4df0a020d1c0e384d8ab2713bc0f5559189e622bc0f5558f90d220ac8ed8424ab1b0f0c4724dff91c237fc4b6929aab17162438d8dfaab133e045a455878e3e187c3685585a60a511a725cbe317ca392c96b55838e021c1c47955818bae39b2abfce2b1c354f0e34c93c2aafb020406350b991c2098c85c8d6320154cee99d84a52af73594221505da0ba390aabcc21b03dd55de6b5842caa33160ca8c557584c6402aab9cdb71b7618cc30686192aa550be095942eaae3087c10c88f0aadf023ca52556d90be21cc42e556b8d361a7470b55698dfe1c3c37e556797c63efc5f255658c221b5433f90d0aac7238c2578051215540f646e80e52079558630e90baaabf21a4429531f8d2a4c7aaaec5d12a253b6e2578edaaab7546c852555989e61374854513581360f541c05155a2aa44d4aab8ae4a26b44d457e555795de2bc44958adcaaab2fdc5fa833911c9554e8c09252aaa30564844554f89e64362aa6c5fb0c02386aaa5c7930646238aaa4c4f3097242a29d3c1bd07fe4e9aaa3c08703d6551649681e8aa8734c46968186aa831da48c2876ca82b0ee4a0a51ada05e095c12781bb235954fe1d883bd076623c2755c8dd1d563852a9ec2a321cd3b6e2818edaaa77201c43c886110b94c060ae9300aa73172c2e78e16a947068c0cf88f0a93b38647db8085293a527ca519102aa6f216c4bb88509cb7237c1ea8e5aaa6b407c25782b12a67255c21d553195963cac57c8afb255e2b747214f699ed2093aa97c7210fe654b646390a6aa57230c34a88af25fd54a6939824caa4f23844618695241648f487d55259cae19caa91c5892a3147960dd91e4aa4340bc13090f6aa3f21fc7884f258f823c927cec58b1f3a237aa8ec08703d5546e19c88e4aa331c7c814551783de545648681f0aa271e9c3f887d6aa232d0411a8b42aa1f13b487651399e921fc47689112a203239c26f9100a27b44f489c8b4116862ce4596893516555436a5884dd2209542e19c83310fad54260e38256aa0f074c9bd4e9391ce427c4c090a2a4cf172c2e78e3aa233043c88c505d94b628e474653ad97c61e845f2527ba4f62382748ce912759454e74891529d433a8482e4e4f9c9e2bf28aad13515fd4eb69d691549d373a6c9338e93179d541674d8bcaaa073a6c5e4500d986e4032a80c4b11116238a983d42b049e09a498351d5a3aa238aa62cfd7298953fe6dc8db528dd53f64129242a4e3348493854fb90f2206c97854f991ce07249f05441a10a385483e9440a9ef14cc0b291e4a5d30b5c19d92e8a33323942779198a22f21f488b53eb820e4faa9a2c63726894de69bc88e6a9eb3494067917aa9e715e486454f190f221fc47182b1096210e292dc3d124b5485e3249216a407144490152078a62481a8e2c80b23893f2e19b86a31f9602644704fcb8d46238403f8fcaa9df0fac15791a8a9db140c82854eb91ba0ee47604d139a1a344a981cdbf260552a602594a8a7c71ea49f154098f5e5022a1ec577287953a61f9833305263fda8ecc3ff23b1539e34985a30b52425a88ec1d1069244729b3d36711c13fce1f58345055e3fca6c9cd851b2610eaa72c6970c1618ec85d4f2ba6b23caaa71d02f0e323b4aa70c33107a20ac41c454df91ba03947605173a2e62372a6ec8df011e41e2a6dc33126115366817826326d34da447054d79182428aa6ac8c52141534e1fe83ff1c29534634c909ea99f439c70a54cd986a4032a65c5890ce553260b194c7809e4312a62ce171cae)) (q (ReplayFast.packedGroup 6 0x45be01c82eca2d745ac8b755f18b0e3abaaf7cfb71c3202140f855ed871224541c555eb9682089c5a155e984c60942af3c26302b214bc12b52038786480aaf2c7f72481578e51c88df14ba4c4474754879c2e514c8784e9794723a5aa60cb23166a56229abc507066a5432abac09b2ae93e4ea818bda9bcb1e94878528b89124a2aaedcd131c2944de08b9546a52b0fc429683472529575e4ac8fdea8b70d641c555b787e24402901c8e505364eca9dbc031276d350e01f803d0ed5577670c82991dc1498646e80e72b654f5628793d4a38334f4ad95417a82e3b448e08e18aa630e540489112a3833f148614fe59fca3862ae4c09b1e514d867508b4916b1410e43f953715963a648aa88510c96410c9b088e11e262c1c5888b2b28da1ec470f864d23ae2d547f088692b9228e48e085cd1d2e237ca988b0f241a498443f88510c96410c9b088e11e2651b43d895c923ae19348e08de32a6e237490685cd11be387c7f088691da640bcaee8d43114a22fc90191d710fe2144326904328da4704aee864b26c2238478987b1241a173446f8fe110d24544adb83e911ca3ebca2d5203a40600dc01891a310ca218442f95d7226e3d241ea83db0fba3c743f0865f2bb544deae688e4abaf045caeb5261997e427c85284f3118631e4930913711ca0ccc46e88690062385443091df021a10941a78de4a26f045c0bf526190d249845658e9922aa44dc7c98c0f192a3d241ea83db185e1f745e8955520b221843b18c6d178223946008f2f1ece4d5a930c86111ca237493080370062477cae65261a62a4f4ca2d9260abb7493c7a755b790c23f826a1d5dd1da6350c8a895b7098a218427988691f5a516c4724d4390d2350c901817310c237926a1c869022e0612a2dc8dd12164ea4ad255dd8996131c1265203a18e498406580d31b0d470643f88510c96410c9b088e128da3f84ae48f130f62387c47288dd10d241348e08ec1010e4d0495988612362045c14995cb264a354c0f953f1866638526f2c8e511ba34dc0bf80312b96347c0419173271a0394af088dea3d30cd4ad25361a08651b43d8887f10a219348eb8fe12b924d8446f93052bc21ec446f87f50fbe162443f8ed51ed240bc1d683a928fa47a46f291cb07020acc3ac8788a6c3475c131887f10a2193476a55e1a60a525a794cf290701410e41287af1fc2475c82195e111be4d849f8920304c63b52901c8251fc221fca9b95e126c2410c43088df10d21ebc7119203104a3f848eb887f2a6e57849b090432bba516c4308869275646c4472545b9b7a36e43d7945b0eee2f443b782b31e92303c4708f93165631e44308f2f18da41646178acb1d32455446f8a3914ba3a34a988b13226e21a45aa8bf7104a388c64a88e518023d9c6a187e50ec623745e095db2982521c65f9357264a2c145874d439a862392901c7dd0fca537c47255cd9f5e5692794c94f07054fc639f8ef90ebe43c2a6fc8dd1ffe3b047da94df00624fc2aebc1c707d2137ca328fc52545350e08b91b102fe0a6c73dce7b0ed5577643088690f5e209489593ab23622392a41d48321494dce46e9373219556967689315070e024470c5287821a10929b0c8251fc2475c43f8851208654dcaf093609aa343cc6a890d6ab9f04a48914ea196ca3a8274fcb651d3d3a8e5b28ea2a27f2d9489f4e5f96ca397a8d8c4ef022e108c4ab8424a9fb13741f4842ca7e3574c70a810d27e14d8643088df10d24d843f687d30f9223743d788251c4653f446e87af104a388c15991b107420e8cae79217049e03549999272a9fb53f44729415250e569415492b124c200dc01895dd2ba6350ca1b536191ba237c9b083b911c94d8646e886110d21ebc4128e2310fe4d8439f94fd21e2575c47287571f3a3ca4ae6807d2bba05fc08695d4ab9b43ac9a092b301ca574c6a18de9049a095429882632b994d863d78e23236243c4472875726c24a1a6a1c8e5039246fc6a190f2abab49e4a1f55cd91c24476462869521494d861588f28a36323743d78e230566576c46e811702fe00c4a94942724e6576487580cb04a9576e90695db236207242798117284e07aa943c3d511ba0cc4a60920d236207246f454c191ba0e0498a9261006e00c4ad680972ba557760188037010601f4ae9526191ba4f4c93051b1a41a25f4aed55e190fe20947f0953710a2410caf088692362045c0bf55cfa2a20e8c1cf8381242e072490651b191ba162443f8037006246c446e886110be00c472485890fea21a43d788251c4621fcae788e511ba1fd43d78825265257748b982b30e7e53041989111071248341d481c9242d573e88694970fca1f843ac8f1d0bba23948b995cf0f12020c6aa82b30e7e3ccc19b83351c2a477c0868f01030a4a1c90684310392437a943cd5501de392443f838307b20c1ca359179087213a44708e3d024e3574a32928726c219d43449048a363218443487af104a388c72488e52652574c19b807d2236394c79981c9205a238476891b1214a16ac38f81130d8244740c255d987520eb41c0511da0c219d2a41c97d214557863d788e52bc24ca446e55e18fea21fc41295372086475c7f087af2bc2520c88e95d911b94476aee88e5066216243fa8fe110d221fc8218e230e6a44744728fe110fe237405d95cca23b2374ae69341006e2184ae9938d223a) (q (ReplayFast.packedGroup 6 0x239ab40c8772d01579e0e995e6ac97592c471571b91ba00dc07c90caac47588c473529583824a52acac3e92b2955462999550a787174c9e15719872a143c19883d101260ac41c6552f911254ba938cd1f24e1513e6908d1d289d59061f3814f09124bcaa7bc1bb29ed470e8ed91c29fdb0fe47f654b98d2252e2af2c7292bc9571e14595c6a5d30fac97453eb87fe4faaa77c33329dd5beeb7d9640ac3f355cb0f4e9f806e039c0d08045217945968b28e9eae2f237c9e49078ae2b238435085b50e2e3c5ab6eca7114de5b7492a50e7853e439a8f2c14b23c95c4e0a681491c294ec69d88e9eae0b238446587172e095c4638b8ea18d1e1bf2805d00b1a9242caa60cb4922c55beeb7d94c09cab3954750570f8c363fc2b3fc20d2cfd4a5e26f9296ae1b0bfc181909cae173e0c8985165a2c23e048b257098b0619cab83c8e1119616dc38f97058c3e4da2960d2c120195c0e9308ed0ae033f1421e56ff80823862b32cbeb2cc95bf675894aaa0df50d4837562b82a658aab36c6492cd95beeb708b48adf3052cb7bcfa525555bd6b0c8eb10552443ab79c2a91c315bc647187f525d55bbe75e9484ab3b1c7cace501b901e406ab55ca7114de5aac92a56b387b65acab76c42d1232109ab75d1db2bed5ba61348256ac070524b0156e79c923ac483c4e4792d6391ab72ce291c955b8e91e90faad5b5ab446f56e1a0ca2cb2b6fc07d286d5b76715954cadb75b5c46f567dacfa237a7f6c1491fd95b6647381d30a62575ab6bc09b04e24272ac4d58911c1417e5a08b43272e08ac113905eadab0acc79455958a625652b69cbd72d5d5b461318ed4ad9f59047c08b48acd759ac46f56cd80623852acec6192b395a861ea96a0ad970cc472c9112ac5300f4b145101a202239ab64c3311cb20e2ab63c19915b95b1607a946aad870b749a756c19c765afe72b8850a773124c9dc56bd96ba3a8ab5dc80f2085519e69f9466ad732be4b3056b790aa262c42856b582a6573a6eed2731bb95ace1a696a09ebf13847af56b1a0c22bc2b57cbe92cc95ab61388e70ad5738a4aa656a98396073470a56a79a92355ca0d56a5807e00f43b256a38632430ab50c09707015a7e7c18b22ad3b563c42a569b8e36532a7a5cf8322bd3f9e7688fe6a0e72f8c5f293ad0f3a23ca744ce8920e63d2ab4ccbe92cca3012b4bcf451149594e5778af127ae389cb29564196462caca318b352c815a566098f589fcf0e2c1c382a51fcd5a4e5ac8ea0ad233e0c5918b34a78b0e2cad693c4ad1f3edc0f950b9813642e2840c09b21015a3615590e6ad1702341c45689900e406ab43c097213949064639240ad0b0244a554f65811e03947b25683aa72385c2c28e3ead03206c31f93fe9fdb075cb014fe99fd23fb2b3fd3c9294959f604d909cacf3237c7a487ed20f23ac4b0c9678acf73e7472256799b0a0e0ab3bd42b0fb159d675894a4a0d341a45e05673877a43b2aaad1672aa959c634886931c2d581e5a09607168553e60e381bb29f2238286fc10f21bd55d6aba88e0acdf186485d566d8e2e1bf2b35d3c91c89599e56e9666a45f0724351824c9b8b371491754b98c8a1864a5c5667a022599aa62c587298959a6430885caccf3e0c99f9600aca71a1c3458e1aa74f042c9d35455968258145a14ddd8216437a6ebcdd71bba19da90ec8e7067a487299ad33528aa0612b2ad6551c353e5e7cb9652a2d304349c853bf82320612a53c25b049d44be8978f4a9ce73e747395601ac0228e4a535611ac224efa837d61120dd5556aaa91689cab28e4b008e54a29355548a44f5daaaa3d72728ca391ca1458651c960122c139f651c96011cf9404651c9010a76328e4b0093b09d0f28e4b008e869d1f28e47474e8d94723a327c1d6011f0539feb008a391cfd3a0eb008e83162a2ca2791d6111e453d2eb088f4aaccb55545fd5663ac022c42b30d601161d597eaaa8bfcacbb023403b90ceacb713cc26f909eacb3067c0c256578c9221844078f56acab238c39d91d512ce3aba7bdcf7b21313b2675e926e9fdb3fb47648f06aca7010486256518e36160ca92523d8daa48f2b27c10d21bd593608b84df0849592e3fc92eaac93046c86f5647a3b64bcab22cf811655590e71e933cac832d2c58c915eab2358ecac8563f866a556ab1eced111c958ee04388e4a85f143ca1756398b1237ac8f15637aa02129c42856358fea1f6ab19c81b20e958c62c4887f0ced488e2bd9222a2c7458c750562b807a58aab17c86910a5534647388af29a158b67a487f1070558ae0869629892605fab13c10f2b255896430880f10a5588e850898d2ab558861578384a797237c3fa93caac3f3654b0ecd711c31586e38c868f23a158666aa8d3d28cd422e1ec908aac2f35bc6b58186ab7337acadc5615823a041c86f5613822e564a9c0c5010a1e4e04473548d97a252345e9561199a21444669505b9676416ab07ce3d0a2220f4954560d91ce206c854560ba3da1c6c37e560989ba239c27991bf13224282b03c6db04562382b02c239046a3862880c1c72201580e08691a4ac032c140e48b06a73323845968b392731575e47395d721fd57fe216891d085157f669d8e18a52b141c94a55fba86a31faafcc8e70a0e4482afbc64920e945be1e1916ea3d705748f555ef9fa657baafad1651d3d57ce04c83371ca5) (ReplayFast.packedGroup 6 0x237c70a804b1c893e6669f8f98aae30c7cab8583d810e501cbde583bab365ef2c1bc8dd27a660dac1ac5d70baa60d2c1cd0150c9e194477a58379d6245eac1acebf1c2e3bd4895583391ba06748cd8eb13063020c87553f98f4e4fe2c17c3bf247d4af68d392bcaf7b4214bde552b9dea54aac16c08b1bc160ae2449286b05322bc8c088a4a5274a4c46f575391be0394ba9582780fa43aac12cd891c31608e04b90ceadbf52a4b6f8e14b04322bc9f95271a4e2088c11488f0a7e71e9c9f9581f8c36494ac0ec1171f91468e19a850123465854ad2581b928e42c2c0cd1f127924242c0bc3c52585605642a9813931e214a8b4c48922d13976473850123464412bedd7db0f2a39727fbc4071fed604646e83c327b9531e9ce94c6b01f1f6c46e8083284950c6472943121b54a76590939916764a726a5cd1f1a32024476883869a8b35146a590dab01b238c3f6874721dd353e6ab8d4f21b5516e1a8945ab017385c98291e0b0130ccc157910eb00f0e5404880e5220560162c4947cabbf14bc85056fb90d2219c0c257b789ca5eda73fce9726b22b94b5c8b231cfe5bec7c1542f855e0ff4a17501da03a577a9eac2af27a952b61dc94acb007218c42955a391be0f5cad156e1907231e273ece7d2dc15a1646f80e52d09600603d97ceafff0a648cd57fd91be29749889010aff70f9c7e2928aaff3238c858894b1ddd474e3a091d2afef239c77a909eafeb01fc86757f39ae2359485b53e191ce1a8c9f057f18d464292bf7d5af06624432bf6d1f727a657f27edc8e70f4e3f6abf5c8e71182567abf4d51b07225062bf3ced128315f966b08d6d216d5f8e8ef8fa2a587124496156458a4a14ac4784e5590d21224ae056cf83ca0932bd7d0492f5d4dee0dd937a9f073a5c9ac8ae52d72390c7c196cf163239f472a964522c55f86244934aafbf4e6c84457ddaa225b72bedd24f0f2e3972becc5d31d415f5e7e297d5854e110abe9c115089a109abe8c3db1ccd59ce24285212ce55f3e08b81eaa5af0cb496b57cd9c925292be5c45908ba4f22abbd57708495f2675f95609b0b045411a81e8a09709a48254f859f0a3614855517d810245f2be3c12b11c13a8638c8ea0ac37174cb0d5205a40a446ab46c3452d195f16b9688dcaf873d748a557c19f6e0c94ab857bf829e466c0cd57bda602385291dc25b24755eee92790faaf7316dc47054d591ce1a8ca6a4d6b9ad607a2bdbd7ab03d15ed670c8ea72f67012418b57b18fe2174c3eb52cd98f23cbc96657af9c6623cabd6d02f24155eae11b82331c315ea622d90beab771404add579b91be0144138979aaf4f03ac86a542d824250b2bd2c121033543d687a90f912fe23826c5c0812195360e6c18d8b2045422e27f908aaf47072c0e69084af431c64815579f9d7e5032bccc52f2f3155be46f80e52add5e76090844d25515e6e46f83db2cf95e660b282692a115e5e4079420af2b069c0d48e18af27174cb1a5791a142264484f54dd91be0394a6e578f96923a8aabfc6e12afe5812bc6d1db10a15ccea819732af1708b48605789ad4a061abc3c6fb10a15e1601e83bb218d5e0e9e488f104be038abc0c03f24215dfe2db90f6ac1b239c35188c32c19578e46e8a4b2bc55df608c9390aef7346c68c8d1d25555de65f6965ea7634ec48b090652be95dde2449774ad3b5a74428568d85ae5a32bbac11703095dce9469771a70e5ac2bb7c8e311be174c2c495b8a1c3161c83b875d21c15db67258e272acd5dae1d9923eaed3122408b9390ae775cec61357678f6a4892bb2c73f2c95429e3f788c90e42429abb1c8692ec3216c42a864b1c755d7e939824caebb594c8b0575ba4e6093292cd25928f95d66244811709de10bababc09722255d562fd90e8ace713acb394ea58b563d3a791cf231d495d4e0488f78aea340b4b74532b87664caaba7c8e10e2e1a3cb9b574da35e4aaaba5c03103014e2647187470ff24e22b70d1632dc23952ba4c5891bd55d1e0d58e189eff174c7bf574591c63af48ea857f1d8d4036612900ca43f0cd490f55b991c6237c38d87f52b715c2638d9708ae8705647b45741aa0a2f6ab72d6e52acd3f460ec8fd0ae6f238430a86d52e6d5cfe4718ebd249616049375253a3da494ab9ec96d1e9d3a2eb0281e8a74f05549d34f2789c20cd47934f37838e3cdab93d72711bd3a7674e8e8aae775cc460b4f37866a3cdab9cd0eb23125a926ebcdd71c355cde7a7896d2441518ea319692ae5f29c4aa68a6ea43b48744ad972ea137256c84d56e982965ba2b9ace8d1c855cce5ed973197da598ab94c3472e515cbe19e8f36ae5b00f41dd90c8a09740b4825572b94e247c453757298a0243faad8c5d5285647b4ad85727812e3de2b67cb19164244c4b675725a79243aab91cc19184d5c860228fc4a99f52a4a67571f813652aa8a4caef03662bc29d8cb191cfa57d4b2293b0ad635ac45774e9ba8e23b4a97fc8c525fd4af647283c3257959466dc8db52ca1568668a8d0d2b4155ce6df86a52ae544661f681c3223144fe89f8e9a9cbf397c74d5141a27e450274ace5f22813c8e7918e949d3b3c8c74e565facbe4522b8ed65f1811598eb2f8c069c9f393cb315155a2aa598a751cb5f1d45598657d9660acf31fd4b3c55bfa83656faa86d50d11cd5a1eb4388dea4831c849204f5f9ebe))))) (q (q (q (ReplayFast.packedGroup 6 0x3c9475e8e291c0221049bb9261317e476c40481c91a42473481258cf91c2230477481c921f63b7c2d7917e9e4b16bc79287be9bab1e9c3f695c11baa1f5ac65c81b0fae21dcc6558cdab821fb43d38877319a4dd49bd98c6b19b206c3eb98cb9baa21426e9d3c12881631eae0955d11bd4ebe9d78f6718493dde198930aab831e9c3f695c11eee1f7c6e888770fda1d1cbf090ee9eef206c43b87df1baa2142ae0c7470fda57043f68f7705b6631a7bbc53311ba23943f6858727b23ddaae0d5c1103621dc3ac88511ba61e22c64c4c92149631e2c38f76a9e7542c8cb53758f4e175c9ba88dd0ca223943f2808729e641dac62c08703d6564427090a2b187072434c8de8a74b3e6c75f537ba6f6249c9d24ff991ce203c7fc509b91ce426c7ef58c187d24092c5fc7dd0fca60c2c5ec2b107b60e32812ce191f8a4092c5dce3d0256415a880c8e707e214bc88052e79f3a4b9ac5cce3b250962de19e94ac9db316244438ed89e7b220c79e58b584e201440cd58b389123ebac18c8dd1d6260c470c4f3d8ffa3cf28e5c507239662c677a88e6b15f13cc26e97f6b15b044c0ce8184a12f168c2d39096a2f30ac48bc563d9a3e3464a8d963d283539fe351966cae5f37246e393112e5e237a946cf81251a2382908ce170b06484291ccf9d0b1248e484e4f838a5e3ee2727ce4f15de455474c8acb12522bc26c3cd8711bd39f673e8f82b03f36dcc0f58919b6e6242b41d0212d05497e6dd925e9d0f3a1c73f54c79a22531abe4cdb72f91614e7439852af3f36f4bcf52ff8f4e4bfac38d87111c9611ec2388dea3a7202c8e958ab85b65892be8d7d111c55e16bc288dcaf435e8446f58a9878a56d2b96d72d11b9487690e88e69e6f3cdc4735729ae52239a7a8c8e71ea243fac53c8e72152262484f5477a8ee23827e8c3431fa1601e0419806b14b0d340ee92e2a6ab1ec49aa573d91c25cf487d4ff786963fda8dac2dd236955fe371957ea6030b7c98052ada55a307aa40d48111c5535ea6b88e69f1736e46df88e711823e2ac51cd1d1a324f5ac50cd231a3e4f5ac4fce3d032a19e2c4ec7f710ea3cf28ffc86f23fd35f66be8d810871420684088dea0df31b4837571fae3e237ac4dc03f219160963ef87e12091463e8cd8184b133143c7d2589589e622bcb1d9406adb3143427d94a2b12f2374c4b96d90e36174cc4a82db11c61fd42c49899312a0b841d7918f11b962666f593cb1fba239417182e124ee0e9c1d083ab2be6461c47187f511ca16248fc917531325404443850f07ce04a49f59824b1335bbc77e8e2905661ef47a0ced12bd95b6646e88df312a0b841d7918fa31e5f7ac4bd74331294b6e21592db03095a5e82496969ca7238c7838f9f1d8d62561d798951ca6625c1d583af1ca65b647a09895104a209c982980511c621fc3fa94851ed2193442a87590eba1f7c3d8931cb12f625c43f88510c9a3da2c4bc8e305ae0b74a389528b00b0b5c16e927705ae49e4a3895cea427219c31c8854a26b203cc2d56d991ce141cb6c4f41875e394c46f81bb2bd1394e1d783ab1ca63d047298649312a0e9c1d083ab2c66143c89a94750562484c17888dd11ca4ac4a0b80371f69484e93c82db0c920b748ef963322f144d6324962511c6475c43f8825104e2154a1591350f4e1fb43ef8f1d1f3a1624b3e88df121e484a89ac8692856238c287913505665bc446f826311be143c72d95cd11c944d61c091351c92237c38d9804b12b463c46e4e538756476c8eb88e305ba477c04c88dd1ca62392699d0ad1a6642aa72dc8df0136396a820c1172081624e40794d0a083124c82058919e2659babf8d7f111cd3e467148f90af235e44473588f90fe4ffac46c1190c1e07bac45cd39030d60762778293303952ee71d8e1d297562262218921087d5d0e2999742b10351acc40521b87e2486aa87c48b2a1d409614c96ecaa8b045c27795452c255d661f38e191f8a0a64bac52ad98424ab481258878d3222bc85452db9a6e4b6ac42c8e505364662c41c0831f8a57fab62c1192cdd51aea3596c501de3f12c40d5b322e63f12c3fc173219161f61f3923f1e0161ee0729172afc30f9c29982db2fc13b26471887f1d9143ce47283b900fa43ca92fc61324bd61e68548ff909e65772c3bc293084d618640d9860b0eb3ac411293c8b0e721dca3f8850b027604c42a5871810a61be1ca90d8b0cb6194473586d80fa50dac35c8e3095e0144c0d9562b0d3424c07685f4a8cf3d241e887d69aa33544a3390d6b0cf239c3d39865a9aa26349c14fd180fa3f42c31ce15273a013c0cd4edb854e3b6a942c63f2509618643b9536b0bf13cc27090a89fa706ec7e951a58376057c08791a4b0bb3d241ea87dab0b721847f056efadde238aabdd57b0871471624b84a3279154767118ef511ba547408591c53076238ac2cc4e1038e5472c2bc1c709c24f3a9aac6a726a96156473869511863b0a83cc8df01d60f3c83c57d59d625134bea529390f2206c97857d7afae3862b7fc2b126753b8670c82971dc1361e6c396ff2525614e73f9692b0a338ec433951eb09f4e1c9eb50f1810e2372a16ce191f8a50b2916c7ed1df21cfc91690f09e071fb4781584d852a0bb2a05c6992815612e7a493b4b0931f943ec584784e255bac22d2b31da1610e3f588f2b083239414c97e8b07f) (ReplayFast.packedGroup 6 0x35e48d84e7391ce3ebc46f88dd1ce63ebc46f98dd066e56bc46e88df310640041df83512dda49fc86e4e73a36224fc14c8e73306a60c4c70823f01223782c71cfaf1da22374a0c84f311ce38ecad558e191ba3ac470c917b2a62349c8a898df9c2a388477a58dd8532636e1a79830a00323749a090eb01ca574a86ecfaf1da260d486e915127bd39ce7d788dd11be24fc14c829b306a3ac4048917b1c8a52946938e7305ca400417358d98bae175437d98d90ba6237c46e86fb0baa175c980954f11c56366c6c82d92a9e238ac6cc5d311be3ffc70a81590df2174c46f88dd0df617542eb98d92302434471083ff27ce50ac906927328125854c4a82b31da2427c19a910eb1b3239c29783fb0a020cd487f81db03ba4214471954f90fe553ac6bc08730ad63562eb85d5230256c43d794d0b1a7021c46e58d18a020cd498a51a38bae17548c088dd0df23ffc9398e15312a38849f391512346427a8d7c335213d5ca62e988df07aa0cc416d88e32e520b8c17090d109120f9cb2b95311f5e574c7689756a1a34a44ad9542fa3024f0645798a6aa9f3f5cb344eff877260c2c1acfaf20495b7e27984dd29a955d646e957507ce129c96586f92dbe60d42e985d50bae237c134967d0a0248346f3ce3b11cd60d64728d211a32174c46f968522a260c2b6fd57507ce129c96588e52dbe59042448159067260d4aba96df11ca0ce47a18de707ce129c965848902b23bfc47086f90dea1becaa796df11ca0ce47a193e72aea0f9c2888fa52dbe239419c8f43131212240ac93c11c4223942e988df04d25ba40e2942ea78350b408b945caa9f174c2eb87cb27ce237c71d8e2104d25ba4930954f2e065564a0c98412bba4eac75893c11c4e62948bd95972152350c47190d1235d60d66f49119022e07142778087047e51740f497591aa6353c2e99834a1a3184c75e567d87ce129c965967d11bd60d66bc983eacfb3e94a168eb13097011472256dfadbe23742e988df0a5e239c124824307ce12244728faf30964f9ca8d8e2130da4f0422582992bfd612eaba83e72dbe12247d785d311be49842eb85d50a5e239c1218eff11c21be471d88dd11be5fc48df8511204a3e949ef984b30614f0647288df1d626074c1f4d7da39a0aa497b56df91ba175c2ea852f11ce09248c088e51bd25b7ca68578991ce40b484d554f8672379c77f88e12aea1bec0ac82692a9e174c2eb88dd24c25e248c087a727ce4c547108fff285e38648cd8111024255cc0c28d7d10d23d5c6e8542f81ca0e54c04983eaf135b7caa78f36ae535ca4473554f8a02239c27b85090a220ce46f38eff11c21be437d81590bae1f2c9f3918111ba56acaa4963b2a9e469cb3788312f11553eaa783c52c762384aa79419077e4eaca519789acde55cc08b882d2f115b7e6f38eff11c255d437c86fb0a5e090c12488e70ba6175c3d387af27ce546c46f918111ba61b4b6f95ab2b220464c4856df9c42237446f84a7262a5b7c7108d7d1c7a3fc46f456dfadbe0ff415798092af65c0a6bec8df094e35f470a983f00960394bdf507b87be41ea77fc1bb2aea04ac13084a702b2174c46f88dd1dfe448c47292e5285e57cc072983e9dff068402280e7006e3bfc85e5509893612a447855758ba655d4297815911be09a4a845035a10a40d29dfc7911d8d5ca61fd852f05c20b8c8169728b08b611486c585f9c2a41f4b2751e591ba4c946f45575aaea239c37c86f50ba617542eb88df1d7e2374b7491e509121be42ea88e70bae3afc2e988df2aea5ba437a86fb29f2237446f88e511ce0564ad78ef530be230c0dd88e0b0bf42a4aac98410c3646ba8f2d1e529f2238477a88c30c3a2394c2f90fb022e498404381e9308258128bfc19d022606227e4c2931f9146be47290bb1dba046435991af276e4adc87d9277300e54be1498d4eaaeb122429986f90baa175c2e98249048614a429186fb02b255d4a9785d50bae239446e85d311be45fc72280e501d64efc8cd94a3234e4f0419c84e328514f0647288e71d7e5e4478d94d109e6238409393c1053250a422e8333085a385423994a8a77f175447385d71d7e23948bf8e3d0ba64efc9f3942b1e362384bcd967d11c63d2444398350e8243443ee552f91ca37a446e557591ba239c75f88df2aea23949308de911ca239c77a81592a5e067430d93beaa5f3b444738ef51c42237c472833930da54bcc2094191d626342abac8e71d7e3c6caba90a4b1a30a4cc1f552f89e65564c2a95758a2255d2868c75521c545fe71e85d511ce175c75f88dd0ba6237c025818d277e4f9ca158f1b1c4623840938f25a78238529dfd0bb1dba4efac67c87f0ce547be27984bd2151374647183db0562558a936c8e30f2249b2972c3e725c959d646f82632ce9375628183e928e94dd6a38824caf73237c81782612f72424ac63c81b10ee21429b2cdb91b6a206c43b9364b1930724c6454d79182535c4be90a4b19b49cc12a58cbaa0243baae0c8770f4e1fb4ae098cb319a2384c6393750e8e3754aae8e6d0fba37443f187e10f1243bc472815923de429c470861f319e2374470826900a2391407280e70fda1e9c333878f0e8e230432e871311e63c9475e917f1c52211c86888410232476c40484ef273d47be3f687470f121e3c3d387dd11ca1f8c46091ef2a5e187c81787130cf2)) (q (ReplayFast.packedGroup 6 0x513422984572791562eac58dd6a7e7392404d88df0e36174c92c560795e22bbc5a08b432c0e1bbc8304e0baf56382cbd5822d2a11382ea84822f1c31382647284dd264561be472808330dd377e70c919b006e06026f5cdeb211a377c70d52bda57a0602a5ace3d28c13f5e91a966e9e2f2394279829b20314e5e9cb95f4a8030e8c3f2910ca72f581c9cb582da60a1f6aa7ec8dd1a32347401b97ed2b65543e1e2950eb0fb3ebcc1a98299a4260c2901d20311c94d2646f87f92f415ce625283fb22493aee2808eba9ea714047a94deda1f637b482b583d91be174c3fa8dea9bdf237c2c48deea5770ee495d4de5824e3beabead273049957ae70e9272a9a3239c40494d0a72f41949cb88e11c4a57ac70c55fd9ade57f2b2ac8e3239e482c7be9654ac7700cca634d938c7e604a8e2c81d10b5426646f85b70fe21c642e99098a45b237c2c487f90e3e16dc84754458f5e1ec48188852aaa318e440d887910b150be42993a11c75422e6d58da920d6422a781cf0311c552f60ab8f689bb304341f68428a783203c9e050d191ca0ee49c64edda05e1c5c1274dff83b6593ac6cc5d731b237fc4738edd11c2231437c85d51c76567a76ecdff11ce3b74c6c90d10df21bec0ac8dd911c6174c2ea87a70fda237c46e93b5297a143ca1791811fa6629c04390892aa206ec7608fb530625644a2285230a5248b48e2944d023261fc0bb93c92aa642fc71e8d92a97b12241f38faf30623484c1a8e3b237d50bea1788e69bb3174c46e83e731b237fc47388df1bb21e9c2ea82490a52148c131956f1dba129486886f9297a4604a68850f314e3f4c279963b293a5f540f68d8903f25292a5ec4a53166143cbeb4dd982b242226ffcdff2bce174c46f4dff8bae17546ff88e11bb2636437c86fb11ba52f46f286fb0df237644708dff11ba52f429788dd0ba6237c0ac8dff10c21be4c6c93012856388c398927304ae60f446e807d1a26032cb9c917ab07b60f4bde4de59c2e238c39f87311bc948969128ebca97b59bca5e811930b160f6c1e8e2128a60fec4709349305214047a8583d89c260f29a4c511118a3d426ffc3fb0a5e43440ac98b309121374c1a8d2111ba605c6ff93490ba60b6416f88df205a60c412b83bf04da097493f987d29fa04341a7982d2f7937fec6c95750df21bd437d88e310fe37fca004dd991ba3764af385d311bd37666ec90d11e2e4c042ea85d71fae0fec29781593166122426e9349306a38ec16c8d212f1260c4754834f250d3c5ec6c95750df21bd437d88e31e2e21fc6ff94009bb3174c46f540187f613748688489306a389c471887f31b21fb4b9f4f178baa175c7eb4edd9dba1beca9d4edd9dba239c1f884dd09121bec37a86f92aea636446e85d50bae174c46f95e71f12238478b85af1196187c868815910f250046ec8dff306a3ebc70d94b51a4260c44209837231238247058d429dbb636437c8edd0a5e17542eb93f29dbb2374c6c90d12aea1be437a86fb1dba608424484dd07e259341dc944b0f4e237c8a895e710f2238478c90291c9260d47ce80e51ef15936c108edd07e2137424490d102b259340ed964f021a4a1c78082991aca60c42e988deac9b237476e982131b2206c24486f90df60564b2693ab052647947dc8e1d00623adc2ea93f89f733aa470a902d1a26095c7dc8e49040a5c12b26c3f1091259329f9cebf2fd560864048edd11ba636437c86fb0ba6175cc1093f311be616427995e7038e046447095612a3a50aa76ed8d90df2206cbf54eb78c363adc76e977cb1b3434437c86f50df663642e985d50bae237c46e9193312a4fac68a8e231a220ff4ae382af2366385c72e85d70baa385c28885010a1e239c470918131a66354c4886192a92046474590fa9cbb6024768835b06ba3974bf995b131ae175c2ea91811c2e1becc6a9891023207a4b0f8861223e2172bf9c8e104c6026c7e981232fe65c3c21e53ebb12a636446e85d311be43440ac93eb1da263746e6803127a245eac6ed0d127d662548c988dd0ba6237c2eb98dd262a5694c188f49276a637c86893eb312a174c46f919331ba4c54c1881590a5e0fec81691a31ea1637e4738fff31bd4fae9f5919311ba174c46f85d70baa1bec980954f11c54fae2e988df1ffe385493993eab1bb174c46f85d70baa1444280850f11ce23848c08fff31be5fc2c4ac5d311ba237c8c985d70baa1be437d95af066a0ccc19b88e72302427cc4a93012a9e238ac4ad273312a38528c9d8d911ba174c46f90d109120f9ca778faf23260cdcc6e988320020d44c1a928701ca5ca470a5193b1b253bc24483e71f5e23742e988df232655d42eb85d521a21be437a86fb02b25b14121824930da617c14c98e32629617e46f88dd09120f9c7d794ef1d6238648bd8e452a6200c47ce890930be633c47156c5b1b253bc24483e71f5e23742e988df2326239caba85d70baa434476886f90dea1bec0ac9817269211fc71d88e32a02128c24b91b1275624fc14c98351d6260c47139531010645ec1df87e522a2350c9388ef51d7a2384b629334b19f38f4c67519391ba0f9c297850131a2464c758902d2e5300c48bd58d9a1a2174c46f85d708d663641f38faf1da25ca42978501066a63448c98f43301260c40ee98e0ae5363641f3846b2aea174cb9488dd0bae434423d98171ce6) (ReplayFast.packedGroup 6 0x174c46f5407810e501acb1d96332c14a1e0868149250e5ffc0c2559b9c7a593a8e9c3e91f59645ec8b88e4b2bb62b47585963b2c6237275fc5af0f72492acb1c8e532c61a8c2e985d50bae3afccae91d328561874acd979928221c5c44391ed24a640a408c8f9d1ef23ce4c2c5917872250a2acdd1d328563884cae88e32b36014425599173075566e8e9959b32c665742ea8e66a3a7174c2ea85d732ba239475f91d30a02388c19a8f8311c65aa4bd1804d2fa1474e29788e50f5e388c04384e1066a474c895951d1f1a50649fd83f107720e5477c94110a021364b5497d31b0d6576bcc995ca537607499c8e14b2bb14bc47283db1e9217542eb8ebf32c61a8ccae87170c3e4a6c1f88f26a537238c44390071bda475494d8e0323da1d044204f398bae658c2ea88e532ba3ce4ca083f10c3e3afc351929101ca1224c8587af2a3a4022c85d42b23da642aa05c7690ece4eac9fd4e6791c61c5c8f6942b1c42421443c90291f3a399a79cc5d50bae3afc79c93e7281563a61dc98e8b2c76584472833511c2141c0e08f82b2c3206cafb56ad91be0144b56595f91c2237c04d826321724f92caec8c30ba6238446f95e7132257da716c7091c5955be46f82632add656e3f187daaf3f36fc787979eb2b323746908d1f1d6245eacabc8e5066a5f9a7ecc5011fb13ede08a8fb7248d655637c87d8b04f609c46e53d18d1e1bfc9e856c5ad8a2382a24c52f2891474e3d791d2ab27021cac9595391c60c848565951904a214aca7ce170c163f5aca6c4e122cf14bc1fd84d8accb5abcb32948d22cd621647283c33109652e2578e64a06f238438f8619206d652646f85cd0b624962be2c8dd00f65f12790cf211c2d651e03e937cb28b02341c251d591c63af476388870b0247529c5c8dd010e0f0c9c5594387f614bcc9c594189e61374c2a8ebf11cd64fe17094eeb27b048c226843cb27749dcae78e14b273071ca2c59378a660932c9ad4d326793f3e0438fceb26714cc9ec593187ae0cf41d8592f90de217c42e5677904e2094b3b592d8dc208844705459866a5162834cbd311c6450c8a390692a0564ae93c8d32b253039c02380e2b24f07140e194c79c2a421401894c69e373bd478d4e6591c60f447325925acde385ac91c0e7006e031a9fed88527664eac9fe577f918a5dfab23c14f0912591abe7ce151c3e01ec71d965b2f9d64860a58ee8aac7238c1eb9562a9f3206ca7c557d81ca55f2c82c64b263156bead799052bd9647ead78389072a2392c8bc8e30556645ac8ec1591ed1646e816852f225164661c4910f1c92144482b591785b242aac8acadd20fe63bac89c51109824292c4acdb91b6a6252b90c8df0896113475883d51c8a4f7cb905911892e128c478590f8fea4e82801c8c30d2a206c9819002b21b3d243fa909ca12f1ec484b590ba17604647e28f00b21304446b481eeb20f3464690949ca2bf34b46988180accf599c8af590587222392c81c64910f22172c80c86908d63f82c7fd3c508854e1e322885ca55b1924a9d4f919f224ab26bfcd7f1af24feaadac51f092a56d28a2d15121d5450e8a19145291a2f6a8f4c50123d15156a2a8037270d63f6472828b233963ee47187f50e8243baa91c8872a45390e74b8e42b1f34eac21258f7882e10740c258f5aa0221e443f8d8911c6466cc5a58f3b1062392a26ceb1289a0aa47d158f181ca0244071519d9a463474bf388e4ab135624b49538796824e1c0ef919cb1df2b94b5c58ed91ca3964a0c50b9a1722382c75c3ed278d63a6c4b91e6a3f71c5c8fd4ff19c423fc485d8e1502323f22c73c07d219d5a8e6918d1d2d4563966908d231a3a1374c604de1a33e05f40d79630b0d32374c3490eaa1bb0b6c739c81b2bed638612c826511e15dae1de976aa8e7237c1ea94729e870abc21e57eda18e4f74bf653358cee1afc33c58cf90fe2152c71c8e70a020fa479d585f90fe5ada7d3cfa726355b1638f85b726d15ca659c8b4caf13239c19e84dd25d25e22800cd332789620e4738501066a44128d1c7150e5223caab2c6152ac95b4e4718bd120b25b4ac6ac8e703a66352815c8df0e3e40aac6fcaef15e21a2434688f2b11b21fca6557478722500cba3551582325454c4653d18e1a1bf2b11d51b066a588ac6ec7e51f2a60b27a0c3311e81635e35190a8afe7024cb1e56a39da20a54b514e8b90c221729c0d3812b55516628094589ea73d4c473521fa43e239ac10c6ff30414d9e2888e3d04164d9a8dbc2ab236d4efe2bf93beb12301240d0819a9ad335a46b68184a9af535c473556391c60ab4ab158d591ce140c7a8566da93659b2873c28b21cd58be8ed84652c5d634e3788850b12b4084c4a4e5d91c62f4c7259146a3671f6c4c387d8a2c745847c09162a7834f0447353eb822e34daabcc1152af1625643b8850aa931444aa45629822e58a2a18c8e51da250c28c9c8a9116e4282bbec64910f22142adcc8e30b1256e2a8ec8210e82490a9fcc3972f5d3ade19a8e089b27219c6c94ebb89ba3aea9e3c109278d48663d692189f73209c71d8f0f2431479627984dd314d359663694349e33584c2778117010a34dcc1a568d85265a32c45c8e5066247d2778cebf29ad571614695c4aa87550c7788d3f31155936279929eb0431c447355649821259226ebc8e31c324b5c1538fc0a89b))) (q (q (ReplayFast.packedGroup 6 0x3f5647184a51fa955e607c88dca17b068402490bca43b5e8c58c929cae8f2f14ba356a991ce5aa490e4dd3829e5172ab0ce1720425582ae7c82f10661db286fc8df04d2565a7c1c3351f0563ce27988af31e53f2e7e28e1905526222b56c8df07aa5bf2cc3d98711c953460ee939aa1e305949795017978e405a78bc3c31e2d4fc619b93f0aceb0b6c3ed4d6b9ae235aaa96c8752a59471e8e388e6af5306b4bd4564984aa249c12857f58a1a41eaaf8c8e3110e57c2738c8dd279245eaa9ece151d5a54f2a47c4891a6d392e725948ea013113480459159d2e64545655009824610eaae4c2b10a1e0f6cae4508b95ba422aa46d7312cc652345eb4d659aca5842811d023129242c2ccbd63b1c29665647299950492090cccb90091ce25fd4a204e71b32a14bc4938249332e237c1ed809b1ce20fd4b2488e7219e2374b3a82a521e256bcb0450f1b32a249c12483f52c92665c46f809b0a5e43c446e96750532433cc2094d1305543c687896269ce3665ccca82431ce23e74b56900929d214bc4738249124e433c37986f71f96385483e90df1c7a21e43395997b32e665412489272b9e374c46e599791ba6654124999705be62f42779579293a0a9471597e10ba6249c2918529219e3f3cc209339010e41b410c97f9054a0b7c2e984ab009e645c9ae950aaff31c6c31a97f91f3a01346928eb5259e519cc1e938f010e126499690c8a71f4e3c9fa57f985be148c29494670fae1fd49ae97f9093255c29c7d9532ae1665e46e99950a5e239c49393c326716656bf090cf332a665c0e7893103a2074c47388e5288240242e9881b271d402646f804d1ce14e3ec4e86990c924e3cc9786ff0e0a4022ccbc8e5332a665cbef83f5234a19240b390cf10f2437c71e8e212b6e1a64a24881b3326636446f96512fee1aec7dd57df91ca5fd4a205997b32e6654bef95b6b32f05a499c88dcafbf344468697df2786237accac8dd037637a4472599382b24222bfac099066e5fd2962c22508be4b12867c8dd219e2392c5ec1692661433e86782b107ce65e4c5e8fc5094a45e4a7495f327364cc4a2050cf894a0f9c8bc908511ba57cc472544983a65122c5ec0931a3212941f391790a1e0ac4c9e88e529d23b44c5e88e507ce143ca748093094a45e48678e15210a638cb1e8489273611fca0088dd01064d02c5ec8df07b662f419b8e15009a5d4c46e50cf8126239403c833703a2433acc8c52f07e211fa87ad0f70cce43d2cc7d55f3069663671d91d6ab6f239c0e095b6aac723741dc8fb49a2b238c68b8d1524f2558aaabc8e509de0ccc14994192fa63b42c25c8df01ce612ab30c33111c93a5e74b96b92cc2555c7214ee19f5a3b8295dc087257555464339550b3175c2c9b0969333133e04cb7598787724662cc2d2af2d71660e78794d6b3030f4468e82a51e8165fe3f587e10fbd3d168248f45215165f69578f4ab2a7238c1529952aa8f13bcaa3597b91ca0cc49915979894a62226e8c8e3210a3742b59c50105625acab84c6472e115f0647385011ebd3f5615883db1fa955c6ab897c0b2ef458c9cc4fd591c642147ea8e14b1ab239c29798d4b2eb3d243f691e89cdf014473759738fda1ea43df59718fda1ea43eb596f96563d2acb6c8e10e2e415acb5cf4907aa1f5abdfc4a72f7d65a6215893d084d659e4708b2d1f022cd4bc755b991be174cadc4e8d9d1a5ae4b3095572e69422e8958ae52cc264545659734a2873cacb4f907f159565068989163227a5e8cca04ff18d363fc2728d12b1ca1598e5f79662ae3b2fbcb8e565f97de597aa82d50517b9540ea819142ae8f540c5ee4ea396963a8ab49cb4b2d25393e7278b24b29f393c5934e839c9e3a0a8aad1551649458e8aa8b26a26345547415601ac0244c2795d60116453a5e74b8f2aa6b33a5c9ac4e8d9d1a3caa79cd56b1e716466af69918b1bb0ee4c6e4ddf8296377a743ce8722c564eea38993a9de33bc44735671ace2653ac98c53132614e1e41393869b5736acba34da59b4a422a973c2d525cd4846a9c92109cfb3a1c73e581f9b7e607aaafc4892abd647e3d3991eb2670b6cc99596585b6616aad7c7a72b5d4f1e1fa8167278d54563079514b20f347cc8350978b9a425ac74c33131d15fce3d397f2b10f621c4734ebb866a3aeac3dd87b11b941ee136907aa15f22cc8574dff87f237faadbd5b711cd5ee613497b8ac770b44b1d525f9b7e497ac36c33730d958f63d3963caf931a94be45893b126239a733ce6711cd448e0a491229ef73dec46f579f9b725e7aa41d48311cd56d61e095b4ad470a94b51518b8b621a848c558c9a3b66322adcd5b911bd610e4049854a013174c34c8ecb20126274c21500991e6642e3f087daadaf0f54b6b529191c621fca425941ad7a397a701c6391e4f219c4294d87a3b6203c81f585f8c92617a7c6c8e1165a3e0489d551d9c3e38ea895ce8d26b15f460959534af47238459590652e513d1e381868f23f63d1c9f386a3118650accb18821214945fe249917e9ccf206c9f0583b91be29749888e50a36f0ccc8db4f399c76653a814c81b29fd3dce38b8f72a0df528c0c24ed98c861c6c76c4e479c8e5952891c1272245376e636914d24c6376c8375799aa0211c442a57ff91ba46248754fc99f925ef26c7cd8f08555036a06942ab2c360acbde5963b2c6) (ReplayFast.packedGroup 6 0x3ffca2b9264b07723947b38c0f17a223848328b2b14964d64898913b11ba60ec52e998522c65e8ccd98bc12282238c82c914718023d748a588df26222b2c7958b352f1e3e4cb988c17184e30bca668e91192a3cbc134984b226a31b4a1a9611197e0fa426e81c7224661b408b9557248e1924c678e15307e354c98792a2b367480c46e56dbadb6206cafb52bd91ca00f495e59a1a37a47dab6dd6db0ce26682b55cdc92dae5aaab6dd6db0c92052c46e88e507720cc4bbd962f09de4c8a8cfc8e507720cc4958977b1f8a214c43498ad25564c8c86882a92a9201f4bf18fa30062103c8cf57d18552112c21d56dbadb64f0c32497d1103666cac10c6993041642e3f5990aafa35b6cbe887af0f62408489f96db2fa21ec4c6985831c75634eb6d97d10f5e1ec481097d90ce2634a89fc8e10ce244fcccd88e2a27f161471d8850a4af2394a8d9793293a1f849918f152ab13e9e4728ed10ba614041f484dd1c12663ca4e8fa7301d5f46b6d85d30d32405447197d111c21c640a586491cd64f4438288e511ba12bcbbd87d726521fdc3f58eb7208a217c3388854afa3143cbe856e980fa4342b6dc8df2db60f6c47196e90f621ebca3685871c755b6e7ce96db2dd21ebc3d890210d3219c43348851112a495ccb656e9add218fc89f88df1f3a631c47183db2db63d1c47056e9a27e206c46f86990c92631c47183db11ba5ba4bcd991311ca238446193e123de131cc0d955f322e352cba6513fa27e19c4cd0513f82961a6446f88dd11ca44fc198919d0c926572b17d8ad10d258bc99792caa27f052c89f519d91ca0a6498a964d233944fe46f913f1e920f6c3eb8f9b11c6175ccc6513f94ba44ac5658e8d22c6237c46e931114963cac82d9131227a3e74b6d8b2b166a2384832978f227e30bc4728f6718023cbc34c8c95181e5d4c324995d1a3a348cb6b82a931a2505c65f989318da66fcc688cbf08965b5c6178f67192a303c249986b2ca23ecc7d2904f253d66fe5e095031eba452c9319611286a53346138c172e623e4c1348bd317a242743be82f5012e55c49a794ef2ba535f65a1992d16815b5e6918d211c9537066e08dc32acd37266e48dcb2acd5ba6b74867133415ba60a588dd1f3a5ba4b6b88e111be0f5434c88e506620ee43318d7d32b95a5e47283311afb0e446be988ab037206c0a8867110a15ba60a586992dd2174cc0d91d10bca1f5ac0dd6e90ba61a64c0d989d1036198c3eb885323fe1fac2f288652d2e1bfc735581b94964d648988acb1d2e458c89e96e9202a2f4c47185d3185e303c34c8c95298a23747ce999b095e0ac44708b2b2f46419438c977b0cc639ac9e8870511ca30047b387d72652179c3f585d90fee606c52d8a7117823cac8a08b352f1e41a47c98f5d1d6e32fc8228ddb275a5cc275bc8e507d256ec75b56e9add266fc31f99ad0d3266fc31f88df11ba3e744728f2710ce476c4138825265e50accdc996b05323e94928851106f247348ce59bfadd2198ccd6866311ba1a64a6288e50ce265747d98d1d1a4634847d2964d204966b6c638e6733595ba634c88dd1f3a5ba4472833509ba645ccdf99630cda4742cdfc3e933725404cd056e991ba5ba433188e509ba645ccae59ad91c65e6c470595d91be3e74338885510d26574cd656e991be132cb744dd1a1420f9c2888d88b3634164b9854c59ea2239cc49880f0f5e1ec481086711d155bde1f392b12ded66eecdd858911c566ee47099bb298a237446f8f5111ce621c3be966111be2374cd8901aa98b66ec7a888e111be2374a629886b36366c44725887b0ce239cc4382b107b622bc34c9893101e1ebc3d888e52b5640847949625012e4c046e8812732695316cdd8f5111c2239c3bd8f9b11ce624c3d794c4b37b239c34c93c0b3773d44cdd588791ce230cc4359bb91ce238447198930f5e1ec4a62516b91ca30047b3916ab373237c9658eb1335942be3f190aeb36f0cd4768941aa6bb4d4470c4ea58dae3a927a8c1c71ea1606e4718f4930364d72cdad8a12db966ce3388850a1eb238434785af0dae43d27a8c8e50a023d4447283350a0265327a8cf5130b565c62ea99709ea3476c4078f50b3630b6ca56594bb296238acd7cef50fb14b561f492d4b35b237c1348e44adaf5b5c46f565591c2230cb2a570bae164e3acd5cd751cb166a671e8dfeaccb599460259a795ca6612905c8e11196482acd2d24f2e79668e0e99190a7eb2cb49fa88e0b2cf5a7ccb3521b85b614b490d56519e5e31b43be8bd1228e3d748a592632c2250d4a668c27182e59445e08493053646c2b8ecd952dd94b5619e84dd25a95abeb57971cb34318fc4338854b33f3554799579daf3a5f5ab28c7730efa594297fc8af25fd4daeba0936aaa0b2f14a8253f5ad3e4fd2cced69f2e15666e28797d0a91b0fdcb465505aa0a5232ca3d9471c296666af999969f7721dca3d586b91c60ac4c35565197ca2f44b9959938ee21f6ac43c8e71012621aadbc8e305620f6cc354f6391be023c0728f62a34b1f941dc87dcafbf476c326847910a155c64348854a3d738548f59338acc721a42448fe0a6d75cc49b59662a7eb2cd49c7cf8126c160f627e84f511e1362e46e80e51b154b3eacc95dca267021c8994eb59da20cc41c64d25891262b2bfcc4a725c9603643b980ca93b174c1dc87e52c69)) (q (ReplayFast.packedGroup 6 0x20447d8518f8826102c8c755a987a20b34ad44eff9a42347c68c8eff11b94d9624693c89e6319247984f9f90ca3e7acd8cbd111c65d04cd858cbb196638c472541b81260e54a0d599b9c924d7ac65d8cb103657dac65d8cb33364d92a46d1b5291a3fb48d58f24a5ab14c496a58cbb196206cbbe4eaf9d8e3abc7a496d4b197238c77988e511ba632c19883b925624d9432496252fa2237447298cb077258bc0a6814930725404bef93a31f5e386401b8eab312e53bac1cc8dd0c924d94be8962f0292053447298cb0772143c095983923b64a0c22091bb1d5560e6471864910fe2142be8c50f02565f44c4c950123b62142c65c8dd11c6632c472936530724054a4e951b25625b6c287812b2fa262648ed9636adb7052cb17d62f2555632ec65863f11be4d94287812b2db6219c8ca9951265e476c413942b2fa24b2c8f08ef532d62374758971eb197632c3d787b12042238c9b288e52a365b6c7b191db23ad3d8e28788df262a237409592271ec6364c46f827111ba612c04d8e1927ca6434c03822304520f7c99658cb8c9223949b296db3196238c8ed91d6b197237446f809b04e262647b198cb1b2758bc0cb92cab197237446f8eb1321a52ac4859144b21b237446f984b30613d8e46f82713096626404d850f11c63d8cc868e19327a4b2c15998caa6cb4d946c9936511c2586c46f983b00a24d9413483db11ba427404884af0c7e5b6c34c984b1f8a66e415884af06f2110c8ed8f26b373219c7938f8f23b6209ccdc919d2856478477a4de587da3792ad1c6492e214d969b2881b2bed4d96c1d88dd26ca568c0a582b1095e238434c977b11ca0cc41dc92b11f8a467c8ed8827104a499c7d18efb2dc64d9c810519fa6ca237434c814b0c92467aad1c3d111be568cb4282692cc2025cb905365a6ca237c2e988e10e32296c46e814b307630bca3e8bd3095e2b2c74c8a4b1d2e458cbd19065165644c489d96db0d3232546078f2f2ef623946008f673216621c6368e4d23b6209c41292cb30222f048a094992596237c2e988e10e32237434c865120423bd4cd79327010e5054bff917524a15266bec98210e0a5b8ca4c8f2b166a5e3c8348f931eba452c93196111d6e4624a345611997e5844a1a94cd184e305cb9893ad24465db2726d83b11ba12bc9b288df0ba6052cbbd88e5310e642c47096db0d323934b1797d93042214c768870510be3c54aac954d2f06239419a8fa6af0742a4aad90490fee603a911cf1524415b8e965814b2ef6238438c8fc52df23bec28893672dc6488c70b52518c0256deb7c85112dc55536472955902965decc6092b72ab6645a726c8dd11ca052cbbd88df0ba6238438c82b10d32193c3288ef5315e4834a3394152a6a3ca471e8121024e39249a88e4d256e4c8c84a8e2b27e2553401890c6b10f239434c88af101e589432786512fee3bd4a0a8eb6a6cb2374c1d805107b609a4c78947d056212bc858814b11c21a64bbd8fc511ca4d94c4395b70e3249448ed8ecd2596110c77d9025256e144428498bb09d20c7c1908e492f054946adb85d332162384c1d84af11ba01441ed826931e2052cbbd8fc526ca239434c86492c5e5f64c108853256e1c1442f8f152ab65564c8b55b791ba2384c1d947d095e01441ed826931e2052cbbd8fc526ca621c63695b711ca3d9c600906516562b2c74c91312276292c74b91632f462f048a09311185e2f4c6078a5d24a23cac7248b352f1e41a47c98f5d2296498c6b287170c924a04a66962f2eda5cea9b2c3e9224935967978c95197e621c6b2547da8fa237447283b906624d9446f814b30760ac425788e12db61a64bbd92b11f8a424c8ed92cb08863bec868941726ce049c03e82f52975424e0a5977b0662237c38c82b10fea174c8498e490b624d7cb7490210f5e4832b71d2cb02965dec4708fc5256e3bec7158e3d2dc551f6470936511be1c640a5983b2db660e4bc990150fea174c3f2951b11ca51f484691f91c9245d4b74c2b12c5e3b44a0b82f922254d9646e814b307601441ed826926ca46d4c7888e524c219248eb887f101e215443492e92c5e5ba4ae95721a36a12bcb9091df1df64b2c09392b724f2571470a5365a6ca60e4bc9990f319e66343b09318a6cb2374c1d88e524c209a41ed8051056212bcba9904323b6203c9658ecd2fae4adc81294170a1213a4190966a9f7738f4c8c51afaa3646bac63d4ef1c2960ee471983b103621dca9b88e13076238cc6388dd0296230c34c8fbab18f631c7334fbb91ca0cd4cb1881b1caa5564c56977b26460ee48c48fbb26ca66bac63c81b318e62543278ef4a4035a848ef583b91c260ecb0d88e511c260ec46e88e32db6052c90091db104e2094933977b3032419c46e88e50772499c412871911c640842d888dd0fea021cc345067ac5e021c868581991ba052cbbd88e530724054c8787f5293a58bca8d968325624c8cb7c803f09c613a428490c723ee068cc0c520191ca238c470983b11ba052c38c96db2ef6480419885d30fea661c88c945729d60a4c8f98e1524e6419ac08c8dd02965dec1e1803d3022124c8bf91f72fda5774b7c82a909c613a42849417065e528a900d2010d3260e480a97933042214cb178e1324ad661635790f6a4cb2cd479599b52d3d60eec1d8ef311c560eec1d88df11ba239419899872232) (q (ReplayFast.packedGroup 6 0x481e7a898cb337a481cb5498cb0fe23a847a888e5077266f42db99650a6264c4a628fdca40f481c470585fa52a617ab54cf511d4246d4c6599bd11be5aa468a85312ea15aa694a985e9d434a54c2f88e2a69323842c49348af2f5e5c32786511e1d54e6a9c8ea0ac5f2f04b17524ba4da492a77ec8e30ff23bf294ad295337a632a94acf51252a5aa2c06d80d11c55aa67a898cb2d5214b4cde56a991c23d44c6588e52d5262dc46f94c52a9962de16d98b730cd5aa6b5488e311be174cc6588e1298a4d22b54d6a911c2632cc338f5111ca0cf41dc91e6ad533d4417082e311ca2384c65868f25fe5aa2905c8e11196482c9124f51b19642bc7a8985b10c266f4956864923b6204440998cf2d6e50ac471932f0cde19ac439887d2366052c3f087e511ca6694a768edb0256140c13081d331225e84c3d98f4b34b238434799a49ea34ab4c658f513376512ccd188e6b3773d44cd18f5111be09c4cdd80510256129cc6588e70d3222bc3d38dd12f7e023c1ed909c9ea3632c47098670a5e3d42781c7ed0e7e1e22cddd8cb11c666ec2eb85d51e06553acddc8e3319639b447399a33196238c73688e70fda1f5c470974f0d1e1c5c29799bb25fa5d9c76457a191be1fc433897a120165874859584d86326132ca8d95108a64952cd1c52f33455b4e5e296d3180955363f897a09e0747b433186651e0550362eb945328195e8646f85d32f41580e0e783ed2c05448e0ed9122ac2f00c4b0b58cbb1960f9caa65997a36e665abfacfbd21695536472954d31965fd4cca944911c6595c47357f5afea638cc65954d31e6238434788dd101e56ac8d797d10912129c965816505623e8c20d8421083e5f9abe8d65711c55f9ea2e97e6afeb4ab4aa6d54d2aea632aaa6d8cb2a9a665447197f511ba3cf4be898cb094e4b2caa6850f11ba5fd488093c32df13cf63fa88e52c6e542c95857d1b1965534cca88e322025a0446e910131965534cca88e32fea1fd447296372a164ac4a2497d11e7a1a640b28d250912377c8fa84e32c121ec43d7995b23221224876816523c2625c1e983c92b8a528cba59276b2b7656c8ca57d1afa2632c25392cb2a9a143c29988dd332a238cbfa87f5220205943eb8f0b2a361f949e196f6afa35534c6591010a5e5fd4cca88e31e7a14cc3fa87d732b6643c3d791958c92206cc109194afeb2394c65954d11be5fd4130809b11ba41e4c2597d1285a2374be8954d22025b54c0b542da1da50b2bfac4a92fe943b624284e9078a43b2b6ad8cb2a9a665447196812201605ec65869911be0594af98261013641e4c258d2509124644c0b8ed1039e5b5495b90813082546c27192272db2067ca51950920f5489e0c080311c2a0a842878384afa34404be888dd3196553446f82613096026c83c85290a4650b4cca968111c55f4646e98cb2a9a237c130984b013641e42948523285a440434c82492be6059469284892c065b5495b82992102546cbf484e3294606040188e1508f65712840c29911be5824cb5991721025f42a16d8990a1e04aca16922701060e54938554db196553486188e122021a648fd85d30baa175cb7191fb0ba6237446f91010d32430cc65954d04d2612c2eb85d52cfa546c9f3944d1c7a38eca72544d894e239477d97f9082e10546a79806acfb38ec4728485094e4b2c46f826930963b448df920d20f659f4a26968501060244a5791511e6640649f884171bc95b8eb7187af1e715b8e25392cb11ba237c134984b11ca237446f8e3b237e5774b42915130f547ee861870322021a648fd88e0aaef55dc991554da18644047a388e0b27f4eac21350c3b19623740b290c30c92129c472993f2ef6349488095750d325534b7188e10e322394a74992731755b8e47196370fea4054a8587af25625bdc99196e30a22209caac554db196059446e977b1a4a55d447296d52eb163c61ed805131e1430e88088e1118664fcc6590c302ca2374bbd8d252aea122447286992a9a1c647f6960d0c92206cc4e833523563824bec992f314a58dc382924f11c643eccd49034aa9b440447088c33196059446e8d252aea239434c881b2daa5532861d0c33196129c880824902ca237469288e52ef62384aba8699299e1c64c5d88e30fea58dca8592b12dee4c8cadb85112ab2213493654cfa186632c0b284890492448c880824311ba5dec692957511ca1a6446f986d2daa377cb3e983505320aa428891cd2a3611eca6758bba246129ca7494c7066e446c9718e492fae4b9428898baa187632c88088e1327e430c29795751fda583634c864910365834c4e9821325e22b47a250c3a202238446198cb048614bc0b288dd1a4a2394bbd8ed12aea122434c90c311be504473750c3adaa377c14c98351f8a61e415496092186208c41d954b2be23bd2b6ac8df2d0a5b54c3d4f63812e39bac9fd8cb091223940b285330662237469283b925625dec868807d327e590417195d2ae3f40b475d5101a202632a8f0c331312e4c2aca8d25508ae5caa8cac6992042642cc978f449f1b3a0c7c656378fca0ee478557339782238c5e890592e655b6e18f8e18b1ff386415498fea37723948e69329264560e68b197a2ac5f2f14b6958a9891662a2be8d51b27e258241fa982aadab1f94c2e4f259cde237a8d5c8e5066a1374c8b92b69fdb1fac3f087da9f63) (ReplayFast.packedGroup 6 0x65c443b947b0fda194481094531f1238e48e25873b0e6604c3ac9992a417238434792f3319640bc90552f3ad522394c6592f30ba652748ed83e707d2255c1f683eb11ce1e9c34c909f290654e4456851102565e24257843b289665fc1539329236a5314c2f8e1923364794089840b030a0544bef98211c1e214abc4d49d07ce238c8ed91d69c1f383c782549da93a420cbc454c591ca3ab4ccf578991ca4bccb54949d31965e243d39329095e174ca9c94c51d6d5e26a4e978921062382bc4d6a9252a239447398e509ba5274c6592f30ba61a3c38c85b702965e24a4491b3220a1f9475986db2212667c955578991ce46d42989788a93b5aa4a4e8d191a36347495b549db1964bcc2e9949d0f4e4b54a9c88e3202a1fc447293b52c065df47e2850f1f460accb25577d91ca020cccf93411d59667eccf88e4aa731a6447088c50e3216dc9c194d521ee209441386b50d6254e43288fb8a5ab5aa4a6288e525e65274c6587a711c6405496a977ca98b052cbbd577d91ca0cf494a84dd293a1a64c6592f311c2231438c85b721ee5df436d91092049527647188e525e6527447394c509ba632c84c88e325e63a7c3c99290a133426447085032912441284cd1f92131531647194c511ca4a54c5988e525e6527494a88e731ca60c49a454c5a98a4d24471599f8106667c875534991ca4bcc47384dd3196174ca4493490a064412a62c8e311ca239c26e88e525e6527494a98cea5e7632c46f92f323b60fa44ab88e70f4e4e0ca4188e10a2204aca6284af308e10ec153919b029662d2a62d2f323b60f9c8eb88e2a5e74bcc46f94c507b6237c0738f54a98b239497988df00a2531434c98cb0f4e41541e283bf282a46948a885d70baa1f9c3f78e3b1eca632ca6287a7252a1a6447291bf11be4bcc02884af331e0394c2393e92956238412f82731c923b9c462941f247e51dc22088ad249e38c4c1e598f8c92663a7b2d59f270614444708f652f39415697994c50d32632c3d388df11ca4a54c14979d0a22473482a9712b053347cc14571380a212bc8128d2304d25e9282ad87d123205bcc3d90551f8a01f4c3b9712a5e7531446f88e511c64bcc8288f9b2f8d414647288df1f36531482888deaf8f237cc6587a70fda4a5447293b50d3262cc24484a7319661f4c1884f32dbe5f1c6e84f9b81ce56ca828d29511ca238cc6587ed0f4e4ed427798cb0d32238c828950130fa1924ab850518f4e1fb4c198fc520a2633ac19cd1f1a423bfcc5f58cfb0fa21a432498cea0a35b7c8e688e10a224142979d6a9252a2394c7292f31a32346c95b52f3b19653143d388df11c61fb4b54929511ca639426e93b525e65404c19983130fa044c22688692ae2052cc3b93170ca247dc7cd803120954bce3d388e30fda2394c7293b5259660c2bd2d19b2f4a3862b5cd8b30912053cc7284dd0a5a5ae497954c5b1c62392b54d6a9278653127cdcf9b1c755316a628f2704c2237c02883db01364272793d6a91e4e3d1c4704f2791be531413498f111be09a4c258f273196531446f805104d20f9ccde979cb1334b2c99154c5b1965aa479387a711c61fb4a6298992b823bc429988e531d2237a778d9710fae658c77858999e4e238cb5498cb0f4e1fb41f394c5313255d43eb5899894e6262a62d6a93196238c472869911c22314a62959f1a2a0cc4ac099711c75528646f94a129160dec7d292cb2df93456c6596a90d32238446294c52b3e238c3f687a711ca34543a395c11de24e942ea94510b6a65cca09839726f9345646f82691e4e2384b5498cb0f4e2394b6f88e30fda4ed41f384a720574b2cc259322a98b3c9caba96a93196238caca8e6c9e4f5aa434c863f10ce3c9c42a8f8f104e50ac33791d0b37b237c1ed837f21393d4695798eea853498ca6694349ca34abc72856199f8a42c421f81211c325864a1456a9b1c6239274ed15b1d39456692691589b573cbca1a52c798e24b1ac4cd2cb31315b4e5e096d2a2b3455ca66915d2bf63c8c64691589d3b45746468e9d22b3404c8975435a86a4562963d4351901453e60b914ea277305c6145131a26244ea741ce83227544f6898913cb32f3a0c89e515d997e45727b6ccbf1ed944be65f912e9c1b1f5c70687d89dc73b8cccb4da79b4e4b1a6e8d7911ba16116c2288e49d5f49bc75755619f1255827dbcd1b1f6d37766878ddcb307660c4735003a006239a9dfd3bf11c54bfe34a92fe9d4b3a944705571891255c2c47c639311d44ce89988e4b303348ccc04daf9b5e36aa7ebcdbb1b7e3f5a6d2cda71b49607e6dd981ea1db148c87658a98a3a62a2c5ec2df31795ea624697a8ac033cacb0050978d3a425a8dbc2cb236d37fe0a98dfeac773434b1d57c99b765f229b5d36b33613cae74b8f2ab0bf46d401b977b0772052475551e591ca476c8ef91e5067e43ca969c33f25a553767a494dcb2cb0dfcbce4ddb997e32546ed97330536124c8d857afa5c63852b56c8df01ce0114722589991be026cc4c96acad1f070426f968e9c033804bd7579d895e5e728c7c299231d5c76b8e9428aefb23941dc92b09d434984c3e56b989120ee477f8eb1250e609c8c34e519ca25ae294ad2951d42201cbbe52079eba4532750cea1240e476ccb2985f2d52174cc6587f11ea23a848da99bd029614c4a62902b1a2a412acb2d08311c1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x618604392b2ac773c2447387b10f5e40c4a8d88e52c760f0c14d9861059e121c8b7957711c25e6caf995a70aee160c2e88e3eb0c33c2447388e51036618471094ff1de945be18d916eaaef2394473881b0d2a230c7fc95592aed63c625788df04d263c2841c4af2596237ca1482691f4a420c1bc8f24a943174471d542991be3ac486f59b19e12239c4078c6d104e20946008bd11d322cac470906522624a1c5aa8bc11d2a238c82c91471eba23947b38f2f185e578452588df14ba3a5c9888f2b22c6416ca3196bd2c5e66c4602914d2e4650a446f826911ca3d9c7978c791e1230bcb9194cd2bf632347b68f23225e404c8078c95259a11bc6388f591826303ca50902aa7fb31c464692cd1eda403c8978f229d3b325474e594b895e4b2c15883d111ca0ee4acb8d3332963f1470c90d1009e54f66f2829900fa54f295dc8e506620ee443384ef010e4aec9fe940b0f9a1f3cc228e2925963af499794e72061442e80188770c8221728dbc8e7118a46dab51c2a9282d5ed615884af25965ed422596a29d033a04885559791ca0cc495851b7a36e239a88bc8bd222d666646f8a5d26225802771c8671fc146de3d39482b0c33c24473986111c646dc771999900fa238478b86952699535e47387a71036535ac78c8e505623b3496588df07b663c4028984b2b2e42c4c7f8e192c320c8428484e92791420e78488e72106238434a88df31e2612c7929965233940ae78488e70d2a23943d387ed118a544c8d291cd2055467646f984b233a3862a89d3052a2545668a59158a97f52fc473526da25e3c8a784d2871e1249b425d851f0a4e3cdc90f814b242a56d44728335029660bcc76918f08166292784d28702963c2279bcf3711c621dc90f926d1c12476c4728335029614bc25d94792ef6645cc5699571c32629620998a5276e52c2704d28702963c22c17d77b11ca0cd4250848d034662b4c1791f71c12655c85f803f0fca4eac9ad876a9f530bcc86a52598e3e4962936d28724da14c47d4826111ca052cc71936d1f5549b69438fa904c22394936910b0392076c0ee99a31f57238493682b1095e23942808f37066a487c0a58fab2ef61374c7188c32caa46ac76891bb26421ebca71931b301d5956090844d088949b64718f3711ca3eac9438fa9205e098447088770fea49b4c7186952ca93cde1f48f371ebe12f4a2c84af224a56ec280901f250e24cc90f814b04aa062cc17d77b31ee655a7afcf37126614047af88e4a8b34a1c0a592151e6e147c29388e528b260bcc4054599f5614047d182b32de13cde943814b1e6e5164264824ca8b323940e394589e6f23942808f36ab6b239419a814b2b6a4af4175848f31d94efe9df8e472e8952ce16f94c89c8f391c4705303a60652cc9829294a43f0fa490f9293333d487e90f852f333e18e4c0a521fa43e2392a96c7250fee54b2ccfc3e9333d3f7e28f84db1fbd434e4728e59265a434accfc8e5066a071c2808fab1d764484298999f210612bc15895bb11c21a54b548899104a225c41393292bc24c148dd9467009242c4043943aad53239428081c71f06380accfc8e50a02071c75d853122423eac47187f52742667c44c96a8b33f239428081c71f06238c43f9536ad534bcc71d52958b0a38faa44c41732ad398e7318e1aabef0124a1d90b0b34749e49ec5705992a404aa71c8e1260a538c30e9368a5e717443eb580ba0621614c0557b98ff217442c297b8aabb557471d4faba50e3eac46f581590ce6052c65c03f0ec9456693191589dc3124c7705287a50e632c97983e92e094a1e97998cb2e0a4a1ccd195f6a50f632c94387f10ba62394979970509ba522494a96a9252a2394c6592f32e0a52241dc999ead530e54c075295a52a5aa447298cb25e65c1426e928729125c749c497b10f521e94810981310d2052cc568ddea7132394c6592f32e0a4e24a4695f6a50f57dcbcd9388ae0b239c34c8fdaabef4bccc6597072bee5aa49c488e5252a122446f930125e65c1447098cb0f4e399ccb19287281a505468c9828abef4bccb82881b2bed5c16b54938911be4a54473970509124c0487a928791ca1374690971d250e3aa287ac8e7252a5aa49c4970511ca053c24498cb25e6238446588df00a243d4c548d2509ba1a3c758921b0bae1754a3f93ef1a3260a46a2814f09123464c1483bf01060f8c8a287a528a6558471081191f923c040c284250116528c1ab8d9b220535167bc8d4501160d041a79960a4375aa446f88e727125c1490d88e5319646cc3f2940d1a3260a29f7d2f331962384465868f2d5238648cd8e25006e4fbcab087a526265ab4bd68e1aa81b053c69284891bbd3516a3f88e1119639847bc902f1c9235149b493ab0c3a5032b82c8e52712239c26e97052d52052c97998ad10d21924c095705ae0a347414c9956ae0b237c02892f331963ac4b828e491ee15c7647282992e394e2697998cb27124bccc6588e30e8e1fb443b90e3301a3e74472929511be61cc34c8e551fb63ebcc728eb11c8a09c4905587391be61cc97998cb301a239cb5c88e5252a5aa4c598489029e129cc7288e30e8e1fb443b90e3224663642978ddf3322664ca44945f1e995ae6b5488e5252a5ae2c39d2f33196238c3a387ed10ee438cc069873252a239447384dd11be5aa41dc814b2ef6633ac39d87311c6) (ReplayFast.packedGroup 6 0x5b1ca144e3f9da238fc6909429260a3cf271fcfc51c325e7481294171bca0c7c190851109e613a417a82f905fa48ec8e692fb29de4ccca8d8e151c7e0e229a9d597277e0ac447288e11e12239c8db935329de5ee46e6951b0f5e54f46908395256250a43f287f5305a3884971804f06125a2c70a52e39e12239c9df88e52b2e3734a8d953d25624d4ca7797b91a4250a43d787f50fca60b471093331c2a49cc9714e3f9a820952a9ecf0911ce3734bdc93bf11ca238434a814b2a7a623cbbd553daa360ac476894171c320be4c2092f72ab13736bdc88e526a653bc78488e1236e565c9df82b111ce1a540a591bf241a54d40938dcd0296347401b8049266250a4a1f93f12f6937367688dcd1a42020ca14910d26525a5ca124dcd85622394a0b8e1905fa645c6e693f0ad2f4d049f857b5a65201f495a57b99e1223848db97b911cd4d4e78488e1236e4efc15888e511ce1a540a58301060a0bd4bdc988f2ef6505c69094291e7a17449a9991f1dea0234710908520854d4e9068f292ea6351c9949172af73346c68f81212ff2410aacbd3bf11ca12bc78488e711c21a540a583b9236a5f841e895972f724d4c8ed8825104e4b2cbda96970f621f343ea8ef52a7a219c81885771c7e3cfc42a553daef64adc7e2953d27195a5e1e882b1095e5a5c98197b31c314d4e9df97e111c23c2447391b720855ee647283b92b2e4efc15884af11c24a1c0a58f0911ce0bd4bdc83af26a649ac46f902f2216476c412882725964c1ca0b977b006e42f407c8f7b3015442ebf08f092086239a7bdc5b11ef55ee61d797b8a77f238c47093bf1e12239c461881b0d2a052c47290a92906556c2798e550f621ebc885977b315a3b44a0c8293224e51ba885c8e71036219c88553bf9e12300447288e120ca2cac9df8acb1d3244c463c904117a2238c9438b551e5e4164a7791a117823a548a38f5d1bbe30bc8ac88e311c23c244738695101e471c43087b10f5e570a8accc6d22b2377c8d088e31e12239c9df8acb11c2052c8db87a71cda476c412882733624c1a8acce9722c65e8cb5e973322b23254893d11902965dec69293392eb247ac93993f1011a449a6efd04111c63c2447388e11bbe45bc8ed91b7208545be47093bf1e12238c472904122de31b49438ddf192a0ee4acb8c0120b22f448328b2b15963a648988b5523422f0474a91471eba3d9c0a5977b1e5e31e4957901311c24efc78488e711c62394820916f250e052cbbd83b92b2e3f1419891a129de1a5446287a7239a622ccbd9899306a5bb4cd08e292212540443493ab007e00c436d87690f223afca9098cca027303c8a58e9722c65e8cb5e9733249a454c8ab915d1e4644bc8098c8d2bf640346098c052c5e518cb4f811709de64849cf516f91ca0ee40a5977b22de5be28d0d1a1277f238c9df8f0911ce55dcc4796c711be29749888a4b1ca155de63c8f2f2aee300447188e5208241645e888e120ca2cac78493bf26b244c49438b5524062f0474a91471eba30bcb208f0911ce219c471880f2a3d5906636886722c65e8cb5e973322b23254b20846907ce43b42948117010e46c478093ab28d6432cbff96a4aaef238c47288e11e12239c9df869527823be44629577236e1e9c3f291cd2d8e237c930987d02f63ed2b63d90f30154efe47190411bbe3d6abdcd2872f7249aa981c8e52d2e470470c4ddf8a665902820c8e31e12239c4708695250e052c820881b118621dc854948309e639543d887af3082377c78488e71036230ca4187af0f6221dc9439537221640c423d865726a64c0c46f4ddfb15a377c713946f08f64d4c46f87f5277d64860a591092596078c12a99212d8e4172820d04123b63a0423d88e31e12239c47091b7208545be208840d315a65ea820cc0111ca3a0423d8c9518f22f4447188e120ca2cac78488e7250e2d547979041178241648b78acb1d3244c474a91471eba4a3c6179839251e4104470916f15963a0478488e7236e1e9ccd85839a26a31b48ac97332d7a3a5cc1c528f875e3a02b7ccf0911ce203c7fc8861262e1444acb92cb2df145be4718e8108f63d6a8accc0f1ece4562787c8e7118a3c3ca415041a3422394740847b1e12239c4708695208245bc4734e819e122384943935311be3a0447388e3321e4a3c60788e51ece480c6008b5514b644ac95d8acb1d1a458cbd196bd2e6649348328b2b22622f0474a8bd120b2451c7ae914b185e53347488a4b18f2052c79791571bb63c24470928726a6237c74088e711c6643c34a880f238e21843d795c29bb731b46ed95fb08d634946468f6d1e4644bc80792cd18e23d646098c052c5e518c795944f24a94aee784928726a6237c74088e711c6643cc05988f11c5602e4128827301638ea947c8e72aba46da740d28724d6238c78488e711c25ee4740928702960b8c17095289d033a048ed90429d034a1c9358e811e12239c0a5977b226a555c9474d81881e65ea740d2870296093447283b91d0236049924e8191c2238c9438e810296093447283b92576388c99257b9a50e4d4c46f8f0911ce1a540a588c50b6e46dc97d97b92a42209441386b5260e3ee2740d2871d0145be407916ea51f052ca948031251d492e47187f924955e6e14c93b2aaef239c8ed88c529060f9c3d687ab249145bec01864111ce22bcc01863d2fed)) (q (ReplayFast.packedGroup 6 0x402475a552d891a39627f3cc791e5e455c9fe570f8c8a5c3a85cc3db21723f9ab1dc50f05be42140949934a853239c34a88af29725fda98dc7db2fde4c6a801c8e71d8646bc97b5757866e5d5ac21c8e7115e610ab9ecacb22c94b0e1db92c2a5b31a64470871725b15e5e45797972c49597647085af0dae51da960cc0f1ece4b02a95d53b0c9654aa9d7d6b127615f068ed880f2f8145b68b693aeaee33d9cb914f8583223e12946d4c1251a5dc2952d92d25494ee608b93b91fe64eec734965d1c293f8e470826103763f8abbfd77f11c134d669a91f6a937238470b949b0c325cf2a12c14b030d399647184af009e0b747325037a06e2382c56c04f24e561c6472833109de61c4c458e18a88b219ca224f6391be09a47b14f17a662631aa99d5012a6653c2b68c64d0c925b429dfce1f2ec152966a494a4ac0353a4b8f570b9ffe510281bc6a5206d3c264348fe0a7d7191477a51b989de46e273ec64910be21cc42a53bb89264eeacc4d78f33123a8a9ddc1c3038a3fcc9dd8e14aa3f218ca8f4e5b91be098c72d53fd98da3cbc9fe5107917e441abb8cb1915ba5304bb88e7cb2130564277848932124faaa32c4ef2b414fae0ac811727d65194bac594db07a6532788c87f101e218c788598bb3163c24b85933f2c0158e6471963911bd3b563898f069e134e3ccc5cb2b166a23849b09773331564569ac9914ad475a8c70c511591ce1ebc88a511d91ce1e9c88e5287a50e3c24130814b1da9588670a93f12c41565e72b96329e133c244709597277e239c40d88e51e2e62b404186951186556c85484f3072a5094a0c93ab20064ac41e283bf250e645c68f942929ae22b40a584af056258ec1f3952d033e068c964926b0a52528c27b96a71b4d54b6470952d23ee350c30f871f334158ee4708f092b2e239c40d88c329061ebc3d8946eb3435f6c87d52c984d648ec0c592c8a007219c8199002b15b3c2447395971036238434a88c32ab642a42799917029662b478488e729f6565ac56d2b72cc662b278bd3bf1e12239cacb881b11c2239446194830f5e1ec434a955b215213ccc8b814b007a0f0c78b99a100fa58ec924907d1c3a400aacbd3bf2b2e347c69094291e12239cca288251a3223944139305101e476c88c951b1dea4ac470e98dd2272352408b9557298d4466acb8d1f277e3484a1491192ce1531e9399246b28b4efc47295971a3e3484a148f0911ce6514a7494c7277e0ac4257994507ce3b3447290ed0912565c68c8d1f010643446909429072a3c2447388e10d2a052c2888509241a56acaa4963f0f5e3c5ca0c942525624eac1df94a331ee4eac1f3848902963c24473886720665a9477a81891dae1074a5a58f7b1ee47dc0c28de528c200c4b528119288238f442590bb011a44e4c1654c7aa6a049cb3894c7011a58f2ca2cf0911c2565c68f91b7277e3484a1482b111ce1a54ca28f0911c2565c68f88e5236e4efc6909429072a0ac42578ecd1f464efc15884af1d9a238447295971a32020c1ca8f0911ce1a540a585110a124834aa4963f0f621ebcc4c9419284a49241e283bf2756528cc7b91f725465a927d1d5351f46049c22396712a364ac41c591112d4e0f141df83d929464f0491f594591ca0e540a58f0911ce0fb4b38951b0f621ebc9589249078a0efcca284f70a125524a5194190816104c0c25945a22265148bd803123bd4f0691d90b4ace3239404193292d2e4ac2acbd3bf0562565c47284af1e12239cb3885112782476c4128827112a5e74841804926524c14a3390b1010e50ea9e0d3bf2ce24f0428895350242049c47282b11e12239c4708695029634747d2941707ce0c7c8df83e707220ac4a8d87b10f5e610497b924909c613a4204840f07b241ba8dfd1bf322e4fc40188e03031e47da9e0d3bf2ce21444a9a8121024e38f447293c105623c2447388e10d2a052c70c92ab006e3b5ca148f0911ce380c9a294b328823bd49f897b4ace323847848ff927824efc47282b12b2e12bc4738695029659c48ed8825104e4b2c76691b51a3a3e9481294170a1213a48e6831f2a361ec477a94a331e24d14944931ca36b4efc257967123b64b2c8da88e502963c2447392ab1c3250a401b97bb091252cca2e810d28824d14a8e57bb91ce209c4129305321638d447086950e3e5794909866b10e65eeab38d3bf11ca3c2447388e10d2a052ca4195590f621ebcc20919b2ce2346c09097f926a559c69559429268a59c28dad3bf11ca565c78488e711c21a540a583b9236a5f84198994b06620f4497491b507720ac4257851125ee54d41c881270242385470c807d006e012481180c6b2973fe4ca591db23be42a4a418e1f00fa3b143d79249231d408e69e9022b29712bc965994aa6a7044cb7d8fe0a7834efcacb8f0911ce238434a93c1118a4d4c88491db104a209cca587a72a26420aca5c2b111ca652c6c882f30092505a6c8c8e525d246d41dc84af0296408c6c881a1006e0c941948d3d018e01f470a8127021a10fc0cd945d0892124491d4d9191ca3f1470c9025087e36448e681272a36651a884c4af11c2346c69191090db65e9402888df0b6e51dabd2c8e102965e949229476a6a73c248db88e0ab2f23949df84af1e12239c4708695250e052c158959726a6476c4078825104e4b2c7668e3f02963c244738d1d2ef6) (ReplayFast.packedGroup 6 0x4e4278dcb5529e2239c19a85011e36650c4734f1b9c8213848824f7582b211d423294d327220604126807d30fe35043f293950fb554aea5c952aa9e30ac45e0928715ba23848328b2b1d063a5452d938f21164874b5e950311be3d9c6078c2f18da638c7978c012f86498ca788f7518f23c6c94388df31c653c47ba88e10d2a2b7452d938f21164874b5e871f20ca2cac5e083e72c8657d41f3928717820ac4c7198b3094a3dd463c8c6d185e3d9c56e88e120ca2cac7418e95271e422c90e96bd2a06303c60097c324c61a5438f907f2eda5594b6e934d17a63e4cb989671299a57ec7f38f5918265a6495c93612d22292c80855f594962b7452d8acb2e6a0f9cc59848918f231b46178f671d063a54a818c0f11be638c60097c324c6422c74693612a0a59c4a6695fb1fce3d6460996652bea5da4a27803f24aa64148b092692ca6559cb4c92b917a621fcc87959d1c763c8278dd435299a59c4a8293611e36238434a871f17824d1431c88672426380ca1795012926476c71d95651f26425cc4c4f1b95965cd45258e8ca69b4d14c8798509eeb238434a88791036230c9328f75269a520c78d86b30f5e5464c9254f198da30bc7b38bc1250e2b74470906516563a0c74a8a5b271e422c90e96bd2a06303c46f98e318025f0c93186951e5e0cd428083e909ba645ca7883e90a020cd447098e30d2a0ac438f861f2526206c78f8f752cc639249908faf1e520e4c1c78ed107b23894a9394392b2e1ebc98954f198f2455c8b38a4b29e22b2cb9a8e8d26c25414b3894cd2bf6453c8968f231d12322c9538f59182659940e39939022e149c28f92472d4e4f5c9d88a7124aa5cac24e95baa9e34d149098e0329e238ec44b8e3d257d459e26e83e90a020cd4158852f2e721294a74916726765c7c0ee94d1326a66449989488a87300dc0ac90ed287247da73dca5d21162b74bfe8d42a1a3476ca6995ab21a261b299fc0831b4d350e6a1933f2d2152d61f383db0562129499d94b51e513bae1f398b329d2122487683db26024984b8197572882574c086987b27be3c04abcc3bf24fd590e75296432455369e07295312ffe5fba746ce8d24d25a426e1cf7929b23912badd39b04995d2646f87f52e91426e47384e1038e426ab67d6cf276e5d6a7d4ce5907b60dfc27b93c9265a23c47d48f78addf238438f922b2ddd371e6e58dc71b861c7c6d35053894a414aca8c1c722514afe470871f257d5db625288e10e3e5594ab3976d2456144499d556591c24884ab28511089e110a689c25126ea081c6895695981e3d9cb4a5397ad324e5cb32572b94de5cacca8957909ce5eac1c98eeab36b4044cda50d3810e63b427390d29f47239c3d38fa2ac871444b21597daa0a36b2932c8e10e3e4dfa746ca5b1d1a499446f59b594b6237c7a599b532f9452ebab95d2a6a31f949a8515bb0123852b03c15904ad3c6e322864b1e355b864738db50d3a5fdaba0cbd12e825b82747c091323d3abe927871326fd48e691c8eae9edf22ec7b7570f91ce206c457970f2ad7239cab597f6b32f393cccb5693b29e665acb7cf51329d4e3ecd3994eb33b66749c7996f2d253e0659688e11f0244c2b70c8e320b25de2b82d263299a50d285cc8e103a60cd428390b8a25f476c40d88e703a657e2b47c1172d1d49b640d87af0f6251ba8aec81b2085599680b9664a86b57eca1a915ca4831fcc920515da2ba453c936513bad32498c609913b299a3d649638dab22ba3c8c897914f2e0a3224b7092a6a0b7453c82d5397adae37249cb5163a05e1c6c1285765aeca395a728d3591ca2458c9cc8b2d1d1e350ccb396072f1d45b6a66916d2bf64a9c645915b2e0a452a8a6cf672299525ea4b88992085416e8968c8b1d123c8a8a5ce89225a3c8a6d3d23d1c3618543685773af1e5dcccc451439632450a6d6d671299954ce43c95329b6336c46d68da69bbb345c0a98ddc9ea34d647a89914b34f422c89599a6ae0b323cb82514f991a5c128b8cc7122e13a2664a8e88a2bb32548ae512d992a44b2b2fd65f229d5de6bbc914aa29b597c8a64f2b9e56416ab4fd69f20b5626ec4d88dcb27f13cc419993ea4bb497473d954110d2463285cd0b911c1450e8a1998ab0673464c194fb79a463eda6d2c5271b493c262448f089fbf3f7c47358299a3260a292cd25911bd65f6cbe9666a587149496156b5839e5ad288bc7fb222d36be1ca8daea28739448a14da584da3692a0ec87d214d47a6280997523d23b441ed941d21dd5bceb798eb4abff0ba4aff4f538a5e3d4a7f5caef15e245247f550a391ce229c45b90a2a327464c4735899aace5cc27d1c8e7118a1a5488c563d8d0a4cd2728ce51322942ee68f8d1b02425fe2a30c4931f5d3796471878f10e249baa5ac0912fad3b5ea389330b307239c40d99829a6b34ec69a54d99c9253629a5c48907ce4d2ac7bc11325b543466a08f28b26b0b7cc9a9084ace3303c7b3924ca98f40bc12e8e59323164d66ae9934aaaf203cc2d516b981e45aa88cc8e722324292c6ec8e7101e4292ae8c50f01260e54ae8962d2a1544664c690a0b28b239c71d91b6a7ab4f54c9d5249ae625414b6b8dc92ca64fd278dcf1b11cd66864739029118658cc40d86451dea520a6a1cf2b1669660e47396330c8a192ccc1526b85f65a8a964c8df07ae0ac42878e5b0136))) (q (q (ReplayFast.packedGroup 6 0x443cc7183e714ba39ecbc78f932ef2498c9fc8acb3166122460094df066a1404c688f83047e4984b3d91e8a9bf056493097332ce25334afd8fe71eb2304cb4c92b9298245849348fff303a5d648d894df23d6389c9d587e51d7a4972b3dceb12cf54fe68fe93f925e14ff69fe928711c22cac87e8b551d1a4c445e88bc115ba238ccb797a32d7a3e4cca1910f18da30bc7b38c0f20b241947418e95228e5de49318c79149639ec9b092b92d5e59c4a6695fb1fce3d646098c012d31443e1f388e11ea643f4471871f2de24a443fa82b31fea1e4c90798b30a224984b8196a3221e546cc19591bb1a23ac4280970322f66024018991aa7fb43f447188e110fe4ff44078e8b0c96650ca1453fdb286239a746d0fd11c641645e88bc1250e2b74470906516563a0c5aa8e95228e3d4c63c8f67181e30bc46f8a5b21164e3c525921d2d7a3e4cbbc8e8d10c2238487e88e311be1c7cca493fd101e570cca19114a7fb650c4734e8d98da638c7979263269a455c6008acb2e66390cb388e8d299a4d84afd92b92d32304c7ac994327f93d4e0e4869511ce0cd47a950fd91c243f43248eeb10f23cec87e86491dd654ec470868f31c60f9ca7d881b11863bdcb31963f2ab23924c6c8159316638b4a7e8ed12bba237c89c980e9e7739cccd0978d0a023cea775cbc1250e2b74470906516563a0c87e8a4b32de645490e91410d1e1c5c7b38c0f185e31e41588eeb297231b4c718f2f2c364c441ed90af1bea297473d978f2a065adc5658fb123b6475c5e98c011f265f0c9319435299a59c4a82973129825b5c6e4975c9f63238487e928717820ac477594b918da638cb0d87170d1e5adc9308acb15ba41945958e83149665bcc8a921d22824c441ed90af1bea39ecbc7950314ba3cbc63c8f67181e30bcb59850909ee3004be19263286a5334b389505298245845778af13142452427781b9204a4cb4c3d56b7a3fa380c9fcc5d50bae38ea6face7d11c21a3c38b86490ba65f64c108fed0e0a3c5493095e52092493c8228ec321f651dc3d887af1d1e476c4138e3d0bc648447e287db087e1d84a808854a15f1a3c28083e92d65586e7978e7d18f22b74470906516563a0c525996f322a48748a0868f0e2e19247b38c0f185e237cb0d85d32fb260847f68acb0e0a3c546008e43244257949158e8d2ace493cbc790fb28ee540c71e86190b625f0c93190af249e3c5419a8501264237d49fc50afa08a50d43d794cd242259c4b988f9317a64614bc954b99cfa0ac4470868f0e2e1924a5c90af2c4a5adc7d88e4111ce620ca80887d28560cd428095bb1fb238f4a19833511c23fb49278f4f1c924c84cdb835906be4acaa19c8df2e0650ca775d0fd11c24a1c77582b121fa23843478649297242bc8b388e71ff24454c49880f115e1444ab595b12a3655b470e93d11e2a642c3f088df30ba50cc868933b2e053baec7191671dd60f9c25282b10c92586c2e998211fda056424498b329fa3b449a88ed10ba63d249d087db2a161f949918f33256213cc49f807d2fae3f14b518dd927020bbca5d5351a6a21444af2987926ce020c32497d90d1e20944138d472a364a7c99486b93136462c9084d478ba60e249588d470fca45eca7899aea6cf4e04ab69048b0f314441f3868f25ca61e471e9367109a5c2471d53519da20ac4beb838326a24c6a775ceeb11bd53c601f9904a1fb2384c71869521fa53c41ed82b1267e187c4618e2d334258cc280864d1e525364769533fa1fa3cbc15888e131c631b4a7883db26222f049438add20ca2cac7418b551d2a3d9c6078c2f18f24cfc6d38a5d21164e3c90e96bd2a06369460097c324c650d4a6696712a0a4d845258e7a9c5b0f6c461881b2c7e54c4b3183e729d262cc980914aae4b598c9db56b387b60ac4794809124c23f149548443279a12b424e96b32e4a4094b76811d06a60d3cb4b56b3893a12b415883db28665734ad28393071e12446b08d6320d6531c9e490b4ae4b138c274835106aa5c926d2c8e129e20f6c87e98e305621a5419a85011b4a5acca19970309ba0fa428083351f5e1134089848d09224f34c3b94c71d35369e63c8f2f18da2d545e092871b4e0cd428083e91e52033406b917b2b663b4c0b795cc9b4f369c2888f291c5a025c06691df006245ea716c8e11c5a2b2c6008695185e3ca404888e10e3e3cbc56e906516563a0c74a8f67181e4984c8a996f1c863f1490e93cd2d7a3a94a8196b12f865a44931936132fa50d26d3c8e11c5a2b2c600871f0d2a2b748328b2b1d063a547b38c0f185e48acc8a996f1c864874b5e95032f86498ca1a94cd2ce254149b09691010e369cb584e2d8e3e1a549a28e350c72219c9098e03285e21cc43e88270fd6176c77a924f208a1a04716533fa1fa53c477594f107b643f4a7483e731664c04244933f22975c0c930914aa1fb53c41ed88e110c252e487e95570d2a203c457952b056246bc25295ab1e52025cb9c91152fee5b8470e95c321a2414c99d900108f611f4c9a824ca1fb239c19a94f10a0243f472084e122095ce625283db0a5e5ce41fd95bb278a62f4b0050fd91ce140419a82b1221e5acc29783fb21fa43fc1ad81db1fee5ef2a78cb5511c2237ca7894b91e36555c34a880f115e46bcad5952b22ce4454bfb96e1260a4c7470e9345007e3dd482984190842) (ReplayFast.packedGroup 6 0x239cb8788af1dea502488a873126f220dc3558834ac5b5a7c79598a12c59635677a901504993d4e63c90fd1ece303c5e08c2f250e2b747a98f8d31aa3a24c6a90fd2b92237cc71924910fe410c3fa990f104a209cc1697610ec24c72924d0fd31aa4a1cc71955717823d4cb5a924931aa4a1cc7195571e5e43f4ae488df180231b45e08add1ea63e3452d938f21164e648a0850f18f23d9c6078c2f03a60cd426e8dd51d76506cc8b8e4b24aa4f5c70c92a732ce455c5aa93c31e45455ea8193f52f865414931967122ae453a924cf2f2b92237c6008c6d15ba3e3452d938f21164e648a0850f18f257cc7b38c0f185e2f4c9248b552786292cbf98acb2e4a5cd47258e5d2f86498ca1a94cd2ce25cc47c98e512c5a659a924d55718da2b747c6938f21164e648a08f67181e30bcb5e95031f265f0c9319435299a59c492497312d564a9a744c8e317a2416443f8ef31596638caab996f208631b4412882727323cbc5259141228e3a2447185890fea643cc168f1d2ec13a2646f8a5d26223a247288f932ef2498ca1a94cd2ce23004b99562da4d25b727e6cd352b654a9e56e8a4b202163567a990fd0a1e57ccc6a92a711c651247e690fd31aa4a9c47181590a1e57ccb789291269a0acc3c983e72d6a1224c9e929b2d6a643c9a68861101e570c3d7932929fa58b4b514fcd91be098c04d90791f9a4e1c1f398b325be636493097032c4200c4cac917b2d465bd4b3c950aa5bf0f9c876809b04c6056428795f325be4ddc294847b08de53bcc9d8f9724f607d4c038fcaa70f21fc430880f115e595c9c3966926ee192c0e497f6a54f433c87e4f53a1fa143c63c95f317824a1c56e8f53254e3d4c87e850f18f257cc5e08c2f250e2b74ae482b111be296c38f908b271e5a4cc7195570d2a31b46008f2f149650bc56596b52e6a5c94bf9912d2e5e0ac4ae488df2aae50bcb5a97f32be6143cb9281d309ba4e54c608ebb1e462d529cacadd2b92296c84596931d2a0ac446f955714963cbc6008c6d271e143c63c8f67181e30bc19a84dd1baa506cc8b8e4b24aa4f5c808969f2d7a540cbe1926322ae4e5456598532a0a59c48a7572fae5e2d543248e7d0ba639acc108fed0e0a3c54af288f32092493c82290a92a361ec43d791db104e38ec98e8583007e45eca9288df0e3e1b0c9e692d121295496a9286d1223e4c8422783971c655cbe74a8bd31ece303c7258e5d2f86498ca1a94cd2ce25cc47c996bd2d3e5cbc79552a791c62f4482c887f1de62b2cc8a994f2d26638caab912d20864c4404d91db104a209c79796b51d124a9c471850f2de24a4498282b30f264984ae89956a54f297452592611e5645048a392a716aa1924a1595712b463ebcb8198092c4251c470e8031276e60dc9f6904d30fe4c541aa987ca54f555c63688e31de62b2c82c8bd11ece303c5e08c2f1e565af47c9977924c650d4a66967118025ccacabd93d2d453a2682191db04c6555c77995f331ca498474484dd0a1e0abc149993d32ad3a26c9d94711d3600c4c1b88691e613c8ead9824b1a6944b646f871f10fe56742c4990f2086209498295250d864962bf9d5c911be143cbf993292c595c96a3a811323b65c948ef562d8a1e57cc0498083072a4d04b10572fae5e5ac2a17c50f0c72219c9099345272a54cca17894f041258b28a7d4cd2bf6453c8968f231d12322c9538f5918265a6495c8bd3321e410ca509496a72b143c31c886724264d14a999395285d3d4e87e850f2be64a1c7a998d527fa238c43f920f0c921c5cb2b93f927e65dbcb5a90ed07ce12240ac98d924c262ccad197032c4200c4cac93ed22f660dcaee930f1aee03ac15484e33111483e9fe90fd0a1e4dec46f96f1056664742378475241e10e2c44d9113111483e10181ff26ed4ff686790fca72b08249ca58d591ce0fecc6a50fda1fa4ff490788e322ba638a907c8e1241e1a54c41520f98f243f4471905917a22f049438add11c241945958e8310fe4ff4c8a994f243a45048a38f67181e30bc90793113106555c8218c6d23b620944138f2f239e2d5432488552856292c930957118023ebcbe1926332ea50d4a6696712e665e3c73d92910eb25e4a8e7d5571e5e31b463c88e320b22f445e08add20ca3a0c8a091471ece303c61796bd1f265de49319157239e555c79788e32086209c4128c6d262231e482c8bd11ece303c5e08c2f1132292caf08e7b26c24ae4b579671299a57ec8a7912d1e463a2464592a71eb2304c6009698a39f50d4a66967118025cca907d0fd11c6238443f93fd11be1c7c94899491fea483cc7188e30fea1624bb090431e3a22548865975913265d43eb588391ce0fa42709882a7fb23849fe861f21fa238c7a991cf0c921c5cc71881b11864b649bf99032ada37b48ea86d90da63e7a8e7d28721fa4ff44708f53239e238c920994331c60f9c949881b118658fcaac815931661224c8b985532860f9c94393fd316623847a990fd3236473ac2ad8551d9622b49309703306e4c8c8129419007e1f94c0393ab0db61dac76a937eb28723849fe99433085473e471887f11c2237c38f91cf0b1263ecca49346a7fb4a1c87e88e310fe41645e88add11c241945958e831ece303c5e08c2f18f23d4c9fe86490e2e292cbb7991532de4c4490e9141228e443c87e88e327fa595cc71510f98da)) (q (ReplayFast.packedGroup 6 0x31e461798e507d21374b528e9b288e1fc488685cd14963004aae8e031fc2598c56587591f5a390c5f292552f9a296cb1696bd2a0641d4c7186951ea6638cbed96a51d361e9c88694470b9a55747f0875925221d7c42f87e30fc24ca488b87f125e6140c0e983e9118a1c7c2db924f0da238f430c92a92b0a521c71194051a2612b428f9880a0eb2cb483a95892e8e3c0cb988add165a41d4ac492b92d324534bb8926322da55548b298a32d1e4f5a90ed21d288e1fc49799117221a1734ca28e3b18021f843f1935932ee380c7f094832d7a2b2c3ac88b72a06390c5f298df27ea5d1ca8297051e064ae290ec8df262229749438bc11ea6638c63c95571e5e487456e87a7322a5a4c74a994f18da30bc525926124624a1c52588df24c229748958bc11ea6638c63c95571e5e48741319311322a55bc6e088df0f4e1a5446291b7239a476c812983528ea1234248850b09f259fa6e0cb2d32ee39ecb5e95891b824c4456e92b9202e2f4c779887f15964594c5096d109de5e348124dc198025414ba38add322a5a4c74a95032aae3cbc6368c79185e4534b8292632dae3704a1a93d71f225334903972323b65994701973ca463238c5e8923120b23be4779914720be30043f087e315963cacb5e97331f265c1495c936130a641d45778af1165a1a343448695283a411290ecadd0f4e6454b498e95329e555c6368c2f11c22cac90e90650d2a2314a0e91b7297e5af48c9965d1802209441388ad2a06561452588df14ba5ff49888d4326c25d1ca8293af20e65c129d7ca4b15ba4ae480b8bd30fda3bccc198acb275d5c168a696992e0941ce470956720e61c4cb9b4f0397a6162443f8f0328d93a6eaab84dd07d263943d388df04c63f4474d82932dda537622688df24c25f34a6e8fc4ad4b5f6c7a998e30f4e238434a941d2d4a511c886871f0b9a1f843f1977f2aba493c42f8fe0ad4b3d4cc7197db11c21a54462965d11be5a94930955709ba0fa4c7287a70fda4694be6987d1c5211344348ebd2dda4eacaa056a591c62f4c60098e3250e5f6caab8b5511be5a945e088e120ca2cac9888a4b1cf64d8495c8add1ea66454ca7921d2d7a3e4cb498e952a061a54462965d1e5e31b463c8c2f2a0a45348b098e32fb6555c93084dd07d2219cc7c98c11f8a60d4089848d02e212440bd8ed322f60974075983d2552358c04381c703e545869318acb11c241949438b2b11be4c4473d93612572297426e8add22c24ec49cb977122da5554b72956701060394b9b81c7022e07cc81794a4ad4b498426e83e931ca2bbcc5098311d620f141df917b02e605d40b5842b24fe3b4ac7cc08301ca432cbff817b02f263e4b52537ba8ea5f5a903cf2f18f254149039263286a5334b9196990a1e51d47255705aee25c12bedcf5331c61e9cbed815926f6647429785290a46443499497cb22e61e9c88694470b9a4a44aae97650eb23d5a8b9c7e30fc212942c4848907ce511c2e687a7269a21fcaae94fd2906144445b94752fae45cc6a98d5501e203bca358db111e265e4b078e3105ee468c7678f2caf975f6c86788e2af9b4984c5f537bafb64dec46f595181ce0394c1a57dbb1c623847a987a72fb6511c3f892f30b9a6544ca257db89123d4c470941d31c64bfc87687a7118a1a548e683e711be65448db94bf109222b4930987d306a1f941df80e51df245ec471803f2d4a1d9c9d597db2dda51dc93f97ccb2a314bcca8568f81065a3aa83c8792d1213741318fd12a0e3b4c74d85270a3e1934bef82932dda5a74089816d22f65f2c75850fd8a5e654283ad91515ba40446a14f53a50e3d4c83a90fd2a765bac73999951db2237c0ac88e31caa636413193f3110e1a64af9912f25261924c81907723963884c0f861b0232523c9db818520fa3fc49f88f012a9235bc76893e52b7e1d64c2e5077abe6387483b803f0ec245a4c1b87d930ba385415095aea397238c9f9888723963bd4cd7996b0eb248e276cc8e3110e174c2c48ed91e16643ca4298fb0eb64842b75c8e703a65124b7595f8a0eb41d47a990fd11be098c7c688e326ae4dec8ae5357abe6239c9ab8d111d353e3683a90fd2b92237a9abd35711cd41d683a8b552a7631b47a990fd1ece2f04943912f1f1a41d44738f53252643f4a9d96349f1b239c6009293159621e47b78c0f185e2b74cd0963322ba40a47f08f8d0c8a2f4c77a88651d2a520c886991532de390c45a87e10eb24e64c6f8be52d7a4fd48a3950525725f0c89d563582b257ccb5a929aa0eb3d4c87e9449225e41d47f086452c6a0cd4a9d84dd21fa51249438f53225e41d432294ff322e48dc7f0886510d2193456591ff0a0e074c5aa8c6d2be62f046178add28364f5ca86915d1dea2f4c88687e10eb22f947ac88791ede3f8443484dd0d2a230c92795871c9216c4a378e2326ea53f426298f7336d3d667ac8a5b24c242e2a86c33509ba645c28381d32be6543489095d71fbe344401893b70a4e3a6c8fb93d30826096470c81b531d958d647196f125221d043ac93052c693d6674c98ef329e5cd4b4f96bd1f263004b989671299a3d9c60796931d2a540cbe1926314962cb49fa92b92d32304c7ac92c71b5645acaaa91651f6e49528b5cf671eb245ac8b88f2f20b554ee7a988612a76201c322864b2e1e3d4c95688792d1243f4297991cae1f) (q (ReplayFast.packedGroup 6 0x3a847a997870f4e238434a92f9236e209441388af29ae5f84bbf88df11ca4ba48ed92c3077213cca56988b25620ac46ad978729ae0ac44738f530f4e1a5497c84f311ca0ee4c4588df236e476c961807d1e66609c1b98393071e3ac4074906b2af5356ea38927926ea093c93a8d5b1aba09b4c3e863925b612349308fa92e0161f6a6b82b111ce23848db91db0d2a4be445784f311ca4984c3e917710d25e62a0ec649115a39f4a0e942b27a23ae4c1258278772609abbfc8e1283a22b434a871f260a5dfccbf924f0d6a21cc42f93e32ec13a864729787312e3d4abc3cf532b2a2394bc38ea10c92238c43f88e72cae55c48b186951ea60ee41989523232e0f549308eff23ae3cc4bc6882721c2573277fceff07aa0f9c17082e33166452abc3cea10c92238c43f88e72cae55c47a9978711ca0ee4c468f5322c6239475088e311ce595cbc398d91dfe0564324887f2ae21c5c34a91fd29fa0f9cc1a87a72dbd6236bc6926109de61f2750c8e51ea63a8431c988d0c9a0f54198930b25860ee4127826d24ea4ecc0438d791e6654b4b674ea191ca623447188e722c61a5443f8f5307720cc41ea96691d4255c4b26988d1ea60f54471887f22c60ee447396691d420cc4a989571232e0b8423b82e31f5e452ab26c85520865e3441390e12b9a00dc0738087018d438687088e2ab9b3ebca9895cd2c9a5772870c7d10faa438477a5669901e59a2750c8e7118a1a548db87a72ae2476c7504f6991c621fc3d3978d1d434734750588d91ca238c943887f11ce458c46f959d311a3d4c3268f690e3e1a543fa94811fea5dfc19883b925624456325863911be1c7c47386953292395c71d9115315e410c78483e729fa60d2c46c8e52a47458c47188df250e548c38f988d1c7a58c42c488e70d2a21fc7a983b90fea520497591e30f161e4c1598e271be2421c6e280370062609cb518fc523be3e8421e851103fa48aa843c8e311be162438f887f23c637c46e2917aa2c723840dd9162af0f192446f871b2f0d458e4708f5322c6421caf488e3250e485c470887f2d3638f481d88e32bd24a1c43f92172b71421e46f908707aa054c0ab8e690a1e657a81dc263207557a6472928711c6239c47092172bd221fc8b1991d04a2237c817988d0b1237ec3fa95f325d652049ba8e051c4621444138e78a2c723948b188e111be63a47a95163a50e485c47088e711c621fc2c487f922c637ecb9f8efd24de1cfc7f786992f0e421c0ac91d71e62209c933875d1ed64864b414fefa50e238c43f85891ea6485c8b18dfb0ff25cfc2d68e271fde3da4a5e95e92746423c2fd88e52b660ee48bd982702da572abc3c8e30ff2239c943887f11ca58e4c6c92672f0d3fbe407887f2cae64747f74f2fa58264cc79757378d2a1b547148f532e6e371c462902f11be51dc1eb96e6b12f625c9ec4f2f98f231b479795faa3a31c5ca1591d0abf757ec74e4dc7918a1a542db8dc69cc71e4cb5152e1a5c2398a979d90f0fea410c9798e3aa49b5f0ca829263249a48f2a9bd4352a6e203c6364f53a4063d4a6d6cdad286948f6a669434b00738f4a9955378c7254dcc01887918da50d663c8f2f286941e604d9078aeb761b4bad4dc591c6162443f871f1b8a478c91e85ab1bde5d52a30d4611d4d512e5959690a8431ee476f57db9ad243027a9c8e51ea6638c3d397db0d325084a2588c11ce65facbc88823104250ac3eb87ed11c666544709715200e1c5c8f686b10df9512ea108f5331c65f6ca2588df26221a643d38bc1250e31e48d994211ea6638cbed944b11be1e9cc6c83e70fae1fb447184a5282a4984c148fa311c2143c9bd51b39cfa19248c98f2f23662b74a258a5d21165a4c8958e7d0c9265dc3d3869923264474a6a8825104e22b4a1587d727a23ae2cbbd97722822cb44708a4b2aae31b43d386992326175c2ea8e3b31726634600959f1fc22b2c5e988bd1ca23e4ca81956910ca30bc56e87e10eb2637c5f28e872e6155a63db87dca3671f5c8d987e32ad23ae2b98d73125725c127d1cfa32dbe62cc8125421afb63d4cc7194211ce61e9c46086492892658c34c88e1200e5c44358931ea8433d4cc7197db2896237c3d384dd07d25084af382631fa2555cc7294dd2dda0a4cc9d803122f6654475888691baa43f2a10d7db31c63d4ca10958111c63d4c47098e32fb6512c46f92ff283a39f4bcb88c50e2e49841f484dd0d321e9c70e85d71c1a46cca0a87e3305261f4cd2924f1f8a246471e9477255261dc6ff8e490986576aa10cf5331c65f6c47088c50e2e1a64a108dbd0baa16d4a2899852cd95086c718f5311c25f6ca2588df25fe5e5cc72941d1cfa231438b926107d2137434c87a71c763f84b31942110ca65447d788a922f662fc75c80310fce1b4ccd29477293638f47248e231bfe40b4aed50fd9e62238a97fc8e124c20fa426e87a731b21224a0a92ff30f95f6e7a997db29ae5f6c7a998e30f4e43f4b19881b0c8a3f848ff950711be5614886875f2f3d47fe87e98e32fb6206c7f088652aae1374b3191ff10f23d4c3d388e12e0e429c98f88df11523abc930983323a66302757c8e10d2a1f9c7578eb8afb72d547a998e30f4e2f04617928715ba31e4bed955718da645479796931d2a48745aa97db17824a1c56e8f5331c61e9cc8a96931d2a653caab8f2f18da) (ReplayFast.packedGroup 6 0x193488a4dfba4b64a1c38f88e30b1221fc6fd94811ea63aec29888e70d2a5bbc47192871ea63aec29888e70a6621fc428882524b61c7ca65959d0d8249628c9cdaf2806396424695cca4b34c1492c5481a50e3d4c75d853111c621fca5f833107724ac492d959d2902193488a5481abe63d4c75d853111ce14cc4718f5b10fe406cb5a833107724ac4ab88faf075e5202a5fcf531d7614c4473925b0d2a14cc471887f203652fc462919311ca13cc45694830772476c198991730de3da48ed88c50d2a238c43f871f220e162477e8dc71bca49bc159873925c23df4916850f24c264f4c184f6991be3da401e803f006e00c4cbd98351f8a38a40898869327e61dc3b492d32cba3af27b4cf531d7614c447283b9066261bc473882523b6231434a853311c63d6c43f8f690c9a395c8fb85b51d92237c131850f28e6396c83c80e9327a06b4b22836f25893b26b2e94770daa3b24b9f86610cbe50827b4cf531d7614c4473853311c623941dc887f2036237c46286952ae23da292dcf531d7614c429988e31eb62384b5a852b0a4a23941dc925b0c9a143c19895f325625f9488b8f411ea63aec298853311c63d6c47088e524b619341dc83312562149429597e5222e143c3228d3111c6239c43f886928f25d84412869d2de24c14a1190c89a634f4c6984f41806e00c48ef8e1529de0abc1d2993d1e815f96470850f11be51cc72d82630136348c08981232fca061485b848d30e9445e28788e310fe162477e926f05661eec3c9948323b664f47e696a2a4b73d4c47283b911c23aec29988e30a62239c43f901b2f1a55c47d7850f06624ac472d925b11c616247a98ebb0a6614c4473887f20365e34ab88faf222e49bc01b8e62a22f3d4c75d853311c614c4473887f20365e347ad95711f5e2154432885f077214ac29285891dfa445c3fc926f05661eec3d987bd2192431c3c687931fd2504ca3596a3087a4984a7e91f9313e43a4847924b0e2a380292dcd31006e5a8c70c87930552496c7a04d319ea623844728ebb0a66238c43f83b906624ac472d95f31eb65ad41d7948191c61fd4a77948128e21e4c8fb943f1a625a8a72dc50f11be396c04d83d52de54ee62498117277240fc6f08fe4ade35bc415995d8a5a74b4cc9d553791ce3a44a9b589790d2219c9db4ebb9d76071cc4b59a1a0d60974b354ebb91ca3aecc4bd89711ce668447097871d420ac4ba786950e2e48842888f53250239249af88e4b3433a84c4b88e10c2a239c34a8f532f0e38a447283b932666684158999b11be4b0c4738f532f0e23941dc989711c23a843d394bf2e6e13ccc4552c3a58601f4c91938ca5870ac496193d905ae0b7419883d124f2477ca3893751aba49f41278e831b52531accdc8e10d2a1c7c6e3922125021444ccd58979ea65e1cc4b88e4a4fb0ac49ba824f24ea3574136927c9d43239c75092f926ca5e9cbc3864911c21a5438b82b12a363d4c1e888e507724f6416e82d721ba62ac9588fbb11ca3d4cbc386492586238438b86950faa47f437e87b10f5e1f4415883d1270238840a9810d1dea4c742c1803f22f647dc0bf91f31aee12349af85092d954e06bc38f5327b20b5c16e83b911c2192434a8717056249e4755807d007e626c908966f0d6e1ab49c0999b1bf13eee46f92611f8a3eec46f88e525860ee415883d100fa025cc3696a12eae4e3411f8d970a125a1cb86971705e65ea27ddd27923be574c434979922ee3bec1c88fbaa4fb49f474188f0af4f2d5447393652a363d4cbc392f907a23a8447087d10f5e1ec43ea88e51cae0ee49ec99332c660b7416b82b125624b0cbd388e51e5e4d94a8d8f5311ca0ee403e8f332d7e0dc483856bf9d424a1c56e88e726ca546c97c8f5311ca0ee4bc387af0f62395c9ec98ab256201f4799839127ae64ccc4d8e0315963a64c77994f2f465af48218bd32d7e238438f963305621a548328b2b2d4254cc52d8e3d2e6a3a94ab395a89e5f3ffc46f57a7a4f2477ca3893751c42093c6ae8ef524fa3a0cbd38e83056249f476e824f25860ee41e8931d0b063cbc01f8dcf212247e48bd8e491f8a47c49af8d9d1df55e9e46f927504da5e9a9b2d2f91d4223849b288e52f0e3d4cc4997e11cfa399c32488e70d2a60842e997d932fe1c1478a95e52089399e46f82b11cce192447383d10d2a0ee419893d925d20b74c13953124c249e48ef95d32d6621a42889799239a622c8bb536591ca239c7a9978725f20f4475088e10d2a0ee419893d932660b7416b99a125860ac49b297871ea64f6416b82dd16aa54a475088e1250e1c7cbc392f91ea664cccd082b111ce44d419883b90d2a41945958add1c3e01f4c4d90431c0648345e98acb26be5a8474c8d4114b6485c9c7973510a25e8ca9996bd1c7a3a94ab395a8aa5351c4a94536591be54c4c13947126ea49e48ef824f24ea3574136927d1d065e9e72c88f12f4e0c9418f82f122ed609e46f82b1326644d4961833107a261b4bab96a10726144428491cd3192609c9b299509e5f49d406b826d2d953a0e24e84471df556a6ad48bc11d063a54a818c6d1ece0cc41dc8c0f18024ac4799839127ae63bcb48936126d64ae4be1967122a65a64797589b904a209cc4d931ca5f33a8447088e70d2a5e1c7a987a725f2464ca6b9383104a209cbf0941ca9af23947a9833111ce))))) (q (q (q (ReplayFast.packedGroup 6 0x44c9db95cb00fa4df4b65837102260e0421d8d411ac6491aaa4d97b1da25524a6d56cb822614ac29298e7048a5bec0d581ad2d955ad6b628f5311ca0cc41dc8ebb0a62239c29991c307a244d495892e9250e0ac429585252d6a238434a93c91ea6470c4728ebb07a20ac490483af006e4704870917aa4133d4c8e188e51d7614c4473853307720cc489a92b12d6a238438f86952412144415896c525d23f1477d8e3d257e4da472494e107223b448bb8faf2cc638ec70e8e1500fa626a9e4c8df2d864f2402380e71c8a5c9c120823d1c2a574cb27848d1c7a531a9e4c8df2d86239419883b925625ad447082b11d9a4ba41e88fc51df638f49e4938d1da201f4c8c94711c2a40bc38b8d5d04a94f2671e88df05623ebc08e848d2792531c9c950e19a5e0c5abebd6c51ea63aec29888e70a66470c1e882b120860ebc69952099ea6470c94388e51d7614c447383b907a20cc495896b511c25b14158852b0a4a55ec221930924125f5c223946b1cb2500c36d803721c242d2b62cf5311ca0cc41dc8ebb0a62239c29991c307a244d495892e90a561494b62849d306a5b14a808f5311ca0cc41dc8ebb0a6214cc8e192b125d24a1c8ed84332f1a5f7c32586451e1e2384af9993b2e4a60149985835b27a60d4b628f5311ca0cc41dc8ebb0a6214cc8e192b1327a40dac1ac8e111be1a54b61983511be238407380471c8a3d847bc9727048208f47248e152b363b7ac1ad83509ee0dcc1bf84371e665c5c03e8241047a593c70a583591ce2384a808fc5255260d427992fab06b4094c1a811d10d24efc70a593da5d20ac428795f3327664f4c02947126634ccc998926aad8b3d4c75d853111ca470cb6292c911c2370c8ed911c9b873d4c75d853111ce470c472853307720f4419891352d8a4b2447088c5250e237cb6192b125d20ac429585251d9a370c1b9837f1e6601f4a388e152ba612349e497171ef208f412e80472c2a5914b6d96a2aba738540868d372ba55b167a98ebb0a6214cc8e192872d8a476cb319009206d5b167a988e506620ee475d853111ce470c958852b0a4a5ad447088c52d8a38f477d946b2b663f12804c8e525d20ee4158850f2be664ec804980528e24edc9988d80ad6b4ba428796b52be664ec9bd92791dad4a1e9438f531d7614cc29888e723862394b8c8add1c6a29749c797a3211644ac46f9179181e219c1dc83d106623f848ed82b124265404766882711c21a5489a92b11ece300431c8f8f1eb62f4c2958525075e474469990ad16aa3f14ca096bd1df641a471e97c326d64a1c75d8f530a6618e429888e710ce3e3c8e188e52e32238434a8fe1104e47445aa8e3511be4c448328b2b26c2292c73d536ba6d659c4a9b92c128c22f0495c9699292a5b5c72594912792531c7cc97f49c6b219c7a98ebb0a6623941dc91c307a20cc47f0853111ce484cb8c92b10c723e3c7ad82b11c6945e67a991c322f2237cb618ebb0a6614c447388e52e32238434a88c510ce0ee41e883311fc2476c9099501226a4ac49748f5b05620ebc3d38d33239a622cc1a917702f63aaa6e1c8df1ea6470c1e882b11d7614ac292957b0872110cbeb8e3d28d6011c6e151799ea63aec29888e70a66470c472971911c2231443383b906623f848ed92132a024ac429585252d8a38f477d946b2b663f12b8cc8671eb65c649098fe12a02476c8bc4e3591c21a5441391db10fa21cca8083af268a4c1471a8d331c763bd4cbf8fc50b62493c88f851128ed45e61e882b10a1e57cc8bc992b26f540de47387a711c240dc34a91b725f62094bbf50e1848247da8e1cf531d7614c447391c321c2192c3228ef4a1c33d4c75d853311c614c4473887f2386214442a882721c1470e7a98ebb0a62239c299928711c63d6c8e1803d178200c401b8add1bf62974845969315965cd49c794bf11be0f54607925b0d2a419443f901b18da41645e8852b0a4a239460083311ece57343248b5527a63a541c9838f228e3facbe1969f2d7a5cccb389153286a4b04b4c83af257253bc9b092d328955736bc695712b99470e4728f531d7614cc4718f5b0a5614948e1864d23ee4f4c6d794031cb206b476851c3a97e3d4c19883b91bf63aec29888e70a66238c46f83d524b61a5443f901b2f1a55c4ae680e7010e031a9e9cf5306620ee40438f329bf737ec4724dada572498cb578dac9bf752fc7a98331250e238c43f925b2b3a3aec29888e70d2a14cc6fd803127a6476cbc691c323be483432591151c3e43ccb5096c10566490a9e9cf531d7614c44738533250e238c7ad8dfb007a2f04018803710fe406ca5f8331077230047b3925b2b3a303c34a906515963a64636905917a22b749e9864916aa44541ea95cd10d205d4bb08aef1c3e63bc9ea994f16566504bd18e432d22451cb5e93612f865ccca3c53d3aae23ebcc385479a57259c4b4c9153258250d288ac64d1ea63aec4718531297e0cc41dc92b1222a496a6fdcf531d7614cc471853111ce21fc19883b92562496c34a8f5b0a5614946fd91db2fbe470ca3c91f7322e4f4c0bf8e190826500c86b4dfba97e3d4c1988ebb0a62239c92d86950a66238c7ad887f203614ac2928dfb07aa520432691f72326444c066917aa9031a5443f901b2ae24984ae64dfb9ea63aec4718531250e21fca5f833107724ac492d959d1bf6) (ReplayFast.packedGroup 6 0x45c9758493007a4bcc7f9887f130258a49dd962b276e1934a3897cf1cd201ec2c39823266a237c38f93b8a5e74baca0088c520865aec44a92f311be40f48ed88dd1eb600f4249811702fa361ca139373219257f4aff52eb918623747a98b1915ba393cccb887f28024a5c46289810a222f0482c8f5b15964bac6178e431d2e406c821929d23b622548a092f31496237c52e99992ee6540c98888dd022e21fc32488e52ae25d02988c8dd2622292c7a98b5522865d1c4725741a76e53aaba3d74718da303c46e8f672d665d045e88daca5d74bac46f88dd28023d6c7a9811711ca021c1dc833109de07a4c919871330e35b40ab9298ab4b021c1dc833132465692a75c8dd2b3a46c2be7cf5324e65f3aacecf532b39661e7a988e5330e56766f4829324e54df64728293330d66ae7a988e5010e0ee419884ef03d2031ccd5937ca5d71fd4975833111c94bae46292eb10fe567438f88dd0a2253ac8f9838107aa0e744729949010e626aa75d401118a410a8f9c589104a4c148f994eb11c94bae15982b125d5618647283b930c15006a009563303a2392ab1d56329524d34a1f847111ba500408b848907ce2314a548d690a2241ec472950f1d0a3c047ff915b088e39c29a6c8df11ba3d4c9a688e523d60714c84543faac6500446e94a9287e23940ac8f531bd207149a6929aa87f237ca1f8fff11c950fe08b848902b238548f58031287e0622ab1d40111ba3d4c472981d07724c946f4540191ca500419888dd0772021c6b49563006e3b4427790d8aac7558ca00c8e5101e23744629401295235a4288886127423ffc8ad98d9010e1ebc39894092c7a1dbc9b89540b1b363643d895c2b1b3021c0ac963d1e924ea46c590c922f63864a0a82a931b23ca4065824ea743239446e940102b2237c9d08dbf1b72388c3d798d526524c929d0c8df0fea4e84430880f2b8558f68d290c8a95323747a981c31bd22392a00d40111c950fe70a943f29523e7443f86392c7950062348d6911ba3d4c94b88c513021444043940111be3ffca2788dd1302231494b8d692802144446f8f113011513ea2796271d6245ec8adc03700623b448ad54079ea6070ca0354018a6611d423481591ea64d34a008e2103864634a038f19007e13cc40799052fed5006299934d0fea4e8443f8f53010e50043d78e572cd2519496557afa4e65ebaa00c4ef28025a5cc224d6991ca347c68d92ab1e2235a27a1c46508c23bea6b4c8c311ba3d4c08881590a2235a47a1951711c93d0e46e811102b23d0cade8d6108ca11840c3957b006235c27a1c8dd038a04440ac8f4302b22374232846125061104b0b92729e874edc0c294d324e635bc7a14d71855e49ca6b4cd691ac635c4232846108815dde088815909de5ddcbeecd6d03d135f607583bf018d60267a9808702b2642427797692672122408b927303d200dcc04961f1ff540462e98f0aaa1f148ca87599d94b6237c58c999d26c240446be97dcac4f070cb1352b9a5725abcb2f92631d7650d2898d131227a419458c9154b0c32394c309870a4db122499b52ab89de5feab24d02f0e2e5922965d81d23d54c5e46e8853262e054496592aaa52f2374a1388dd1ea6071c94b59839a4e061a75dd4cd2ce223927a9cf531d7614c429988e7250e206ccc188e1118649b4a4159839ea63aec1d68f531d7614cc298928733065a241e888e72aa258cc32696c5103621e447283b92cc6410c6fb8d1b2baa00dc69b915f05ae0aac14991f7081e35447774df79ea63aec29985250a62239c9438879330658cc326968911ca0ee46fb852b2562660470c81132df606ac0d68e59010e3ccab44d2871d763d4c29988e30a62239c40d998320855b167a98ebb075a3d4c75d8531250e14cccc196c50a62239c29995512c66193440d887911ca0ee4cc096891bee21a4b4692b12386575470c56c59ea63aec29888e7250e206c29999832086238a8e1c1131e0235bcb7d5287a50e3d4c8e183d105623aec295852511ca0ee419896c52d6a64f446f96c324025a8c01b804701ce34d41208e60ad473d4c75d85250a56470cb5a993d2d4664f48e188e511be3d4c94396c32d6a540475d853111ce14cc89a92e91f5e21a4bb088551c3e1934b668ddd1c295a8e46f849d11ca0cc41dc92b11c325a8ccbd831f05f6138ccd0520188664802c9ed6b52d8a470c4728f531d760ee497492870a561494c9e80371a6a054c0ab8eaab27b470cb5a849d2a025b147a988e506620ee475d83d125624a1c158852b0a4a3f14c9e91db086610d4bef966326125b247688daf02265f6ac9ecf531d7614c4473853311ca0ee48e183d1066244d49588fc52d6a54049749287056264f44708695271a3d4c8e1928711ca3aec29888e70a660ee4198913525625ad4c9e88e10d2a540497481131f5e21a4bb088551c3e16c432696cd25521444a3b86db218205d48239354a71b40949c68ed12d4613cc03e92f705f60bc485094712666574c3d897629a6b0f4469a91f7280606c469f94db21aa13dc83555d5806e0ee4b3188510c9a34d469b915f018e043403e95d4ad9b358408e96cd23ed5ad6b5a91db2fae3d4c75d853111ce470c94388e507725ad48ed96632012238434a96c52a923d4c8e192871d7614c4473853311ca0ee41e88331226a5ad48ed96631fc2255cb6292b10562)) (q (ReplayFast.packedGroup 6 0x4a9611092a511c164b64708615325a43ea6b9cd731b32367c47857f191ce4d2cbf858d791ce4d2cc6b58579ea6021cc2b8e2926963bd446f9557022a13bcac981e91ace35ac6b181c9037608d4a3b8e491a22476c40d95eb0856109cc3b99690b5221a49d5927307b6013477d909d2a82540411d93432426660a688d0a5288a640468898c69deb555c38f8f53010e615c68f8d1b2696045427795931ad607a40e481bb038a08d487d94770c3216c4af590a51fc23bd44348e1d2b9557ae27791db1c7661dcaf54d3d9a7a3d4c46e4d3d9a7a021c46e4d3d89de34f468f8d1b1ac64b949a593cf0d4606ec8038235022a07a2972c4a525c9358e6b18d5f03d134f646e8e731ea62374043864909de347c68d8d6b1a7a476c40792cf022a21a40f488551ac6540477d4d3d9ace4f3c3248853022a091cb7d52e99abe5f746b184ef03d15f767a988dc9acf359cbee534b91ca23747a9934b25d253bc9398de89a7334e469e917aa697239446188dd26965f8c97496b32802238c15888bf11722604288938b269e237c38c85d33216344494288670c7e62f41f3885d1cd65bfcac18ed11c224c6caa087e527564eca688cd111a1e34348f59336a69723749a590532d66380c99bc03102ae3f844349336a69f4d3c471534b91ba4ba49a54ecda4e6564a9a5cf5311ca53bc9398de8a81f49cca078e14b18f3d4c0438fff2c4e631a829d0532802238c974934aa0a7230ca0088e3094a4ba446282b10a2214a4291892708ea5bfc8298ecd11ca2374a3588e3094a3d4c15880872c4e53a4a5a8d331e2e62f41e681c5319a4a5c91f54b591ba111ca5a8fc51da2237c7a984ef010e43acbff932d2fde08bca0c841d03d14a5e6b9906ca5d35acc9749901118623747a992972802238c28882df05b20f9c99e99091c2a3564ac988e4b213230ca0088e30a2223141f3905308965bfc46e8f532fc65acc158898100f66424b2d81eb083a3f5c46f83db1d625c9a7ebd10d23124ecac84c8dd1ea601eca8d943711ca237cc84959302325acc4c093451fae3bd2b93c8df00f6025cb93906d0706011cb0f5297a5d25acca0088e3038a070c842990191ba64047018117276e53ac47252e9a802238c97482df05b24a5c93995a4a52f3d4c46e55a5a802238c97485111186569423b933cab4b2374ad296b3252e239404387172802238c97482d905be260471e95331186237446296b311ca021ca0088e30562260428883db1ffe534c7ea96ff1ab256440f591af28b64c5495a553391be54cc2e98e930f5e1ec48f68f291e9259d48c4918525664c6490895531c42545484281fb22364814724857d2afe3c32794d6b3252e3a4c3d788df0ba626043d888c511ca46bc71e88dd010e1c5ca0088e30562144479490031c920e44a9a81191abe494c76885832e364252a9ac08703d607c4a2d8d6325695696974847b280256944715533a4e6239404384f3112656449e793291ab24fc4c2255a585b20b7c939847d04994ba6b59985aafc72374bf192e91a1a661abf1d7e311864ba4ad2940111c623141e896b305621444a99851111862314a0092e92a6a5f8c46e8f5311c60ac41e895ad07025a841048e7501463cd473b8d590386564c4725533aa66214431c864d022e4aa44ab93c51bba49e4aa157e391862374288940111c60ac41e895a52d66113408a97e32552047493c911f1ac218e43268f092ee9447e4289501223e42ac1f591df1a52380cb6652a991ba0ac421d92a92a66127425691df10a218e49db8031092266aabf1cf53022a0714ac988e4aa6b238ca9a8127024212bc1e882b12fc649e480052e986622392ad2c8c50a22500447183d1118612941f396ff05b60ac4221900106622392b50c8c528025a8447183d111ba1444ad288e4ad431444a0088c511c60ac4b5092e92802238cb6188dca5d3230c226940111c614448ef92a9023a385497488e4afc7238c1588e652fc55a861a496a0ad67476c461940111c623742888f532d66045422692a91ac6509c27788e4a84f07a4a1388dcad672394b598827104a2374462940111c6021c9829135112a0ac4288946726523ca4959935cad67230c46e880f23b62314a0088e31302144446f96b311c944d6461940111c6112c8ed851120a644d44728d239a42348c68e84ef20495ca68aa929d2e52613cc7757959a46347cbca978aa80350047ad88e5118a50047d2889120853e967d288dd1ea6021c97981c313024bacb5d811709de51548d793f123b600c486593bd23ed515646188dd1ea65aec08b808709de07a48dc8bc125e64bac0a58fa528aa06ec59588c5252e500456592af16321444b538bd1237a3a648aa9729227a450482c88dd07721f946178e9724665e3ca818f9329824d847a58b552022578a8ded1bd11ba476c95891f6a37b46f49d992b12df65dd42059316a3ef2374277814b23364adc8fb97d300625672b53c8dd2a6a5a9c09092b6ad772314a0096ba9f4b230c4c0929725d614447d29401118a22448214fa591ba13bc7d2984123b6427a979c8dd1ea637a447252b9806e0684a124f9398da3e4c60792b8a5d75004462904311ba045c9758493007a4bcc7f983bb10fe26048ed8895101e361cb1486392f8a5cb4bc293dd28e24dbc3428d3b266a3b8470c858725ce079cc7597ceac53203c44a91db11ba) (ReplayFast.packedGroup 6 0x23726c1d7dd11ca23740438d832992237473287b12a36476447292b91da2543c47184ab02ca021ca8d81c3038a0784c93908521b20aacc7e90db077e5eac1178d492946647a8ecd1d911ca2374bee808703d6139c95c8ed102ca238cc568e192b22096c10c819f2cb235d4118960711c2509423390df08c64d2c01890e71c2a3b8cc7398cd1c921a8c87b559191c6237495c8e19054a2394bee808703d6139c94395911da2543c255816530b25e3caf6838907162384724851123023d8c16c95c70516654c8ed8db321a6635c6b9852920713d8e46e851111c2238c0b288e52a1e5f7404381eb09ce5e3c95c8e19250e5644c2c8e1d1c2a3d8c7718f8531ae1a8c40490571c7a5fe27c2c165319a093447184ab08d211ec7c281849b0713bc0f458ad91ba543c0b2822f1a92444cbc7c3cd29470f64a51978ea1b7239404388e31da2386486d98fd315a360aa64d7dd11c6237447280870f623994b7d84ab0f5e6164a8d94e92b2662142779627308207240dd81c524e623848428e1d317a013ca6498972696401470c9443007e497c7138fbf28155bee4728e3b09de38740f594e924e5399673287b10f5e239446e808711c65f74a8d937d2df638ec41384ef1c3a07ac0f498852c4e610425782b1038a49cca5d82931afe353cac792b71c3215dc024940b065a42c47a483db305a237ab7dc8dd11ca546c7f084ef0296625cb7d959d234e50629bec8dd30ae3f8a732d7dd11ba546c73288e526fa3b32771d02f0e326332cd3cef311c60ac45e988dd1ea62c6456e8e4f14b6669c94e9997228248cc46f871f1cae36646db858324523b8c96e8a4b16aa476c895999d1f7a540c7258f92a253237c471858902b244a4c8e91ad0392238497a934b1be53dce47092290d463dca6a9cd53277a41b427981c9214166d6cda88e69b3323746cc88e520fe3ccc47398e32c66239479988e731c607246cc81bb11c24d2c27780871ffa628cc508ed121b20ee48c4861f1ea62bc457786890d1a49a49508d1110121ebc76188ab114e499479988e731c607244728d99037623849a584ef010e3ff4c5198a11f163b4486c88091d86229c45595570c3e07140e18af115de1a2434692692542386caab815931466284768914915e22bbc0dc8e2b27ae6444c034e1b9c36594c6f698fd0e42196cbde8e52a4cb237c38f92651e3e3dbc6f6957f1c9223ccb588e1b239207a488187eb0f2a0464079982d21ca5f247038659108158ce943963320524faca7c4f8b9b32638c79988e720fe3e2c3d38d109f17072447388e5250e206ca7c8f8b0f5a51bac71c8e51ea637a27b7c8851edd3cce4728f53038e37a27fec8e51ffa3662688c1c71a22239a943c0871ea6607427796272b4247aa7fed51b1ea60cd447394f91bd146068c08ffc9b33239446e8087314662847688d99250e589c799934127e136666cc88e511ba021c943907f2542628cc7188e530b64ce446e585baaae616c47381c72f81638eb0981172a8a13bcb1398e32b42072447081e9269655fca3b8e492c423c24ba0562189de628cc508ed122922bc457781b923b640946a98237265a1424b10803122f564461df83c5046e35249969911222614a4284907b1b460f6446f88e31d4658da6ccc8e511ba021c943914915e22bbc0dc92a11b323bd484d8d8d329a0ee41e283bf06a20d3c3f28ef911c646c4688955703da0564252906111ba021c94381ed320e08dc470932d30ca14a48135061a7ae418471582a7254a59247e78feaac93056468888e130ca59242d78255204e3c346b9852920396536472909b1b1a366446e8087250e4a84c5098a3329a584c08b954509de07240f488e1269655fcc6490a528ee409441388250b6a355c70b8d9f270946c6c5098a315de46c408b8f0902ea07a48ed90251aa645eaca6c8e51b323bd484d994d1b1a344446e8087250e2bc457786890d1a203c8518eb9101e2374a8781591b1a3444043928715e22bbc344868d31463f3c9d38feb1c5e629c756908908ea11bc8318173318a545caf785111e0a36243f181f732aa095275cc8e126963a4cc6288ab02e63ae4b1e50639afa418cb1e4ead810e3ab401890c8b29b555c84d4d8d91ba4a1c0e38de8a1373bd4472833511cd3bd646e928711ca45245788aef03723bd484d8ef511ca2374043928722922bc457781b91b1a071c27095572a1e65341df91329b1b3bd46cc88e511ba4a1c6888de8a137239c84d81c709c214bc28f8d8d077e60f47208ee49b1b23942708087226744cc86c8d8d293e4f5a7f5caf115de06e47f598e10a52095a844d08911be4554a234d11839206eccda91189deb366447288dd010e4a1c95098a13146584c08b954509de07240e381e911c2239c9a5957f214a6324a3b8827104a4e7c2da8e171a9e367e70e959c9b33239446e8087250e584c0e387a711cd484645388e6b36b4d2c47056dd8f4e239ac53c8e72232629c4558f049d47174c127579baf362392bfccd212ff14ce6c5188e531423b447a9808709de589c99c9419066e0ccc83f91eaa67323947a980872c4e0a4c14c93d71b5205a483f93389b534fc4bd74db39b6636a4869578f9f8606128aac5d3049958e647188df0fea237c9829638a257296ccd392332256455494e88df2f1e3a8ca8896dd14b666d2914d229242158e6471887f2c71))) (q (q (ReplayFast.packedGroup 6 0x37a40dd88e1269613bc08b80870fb25054bff91dd264a4acc6a6959d1f8d3f4e7e9985711c1433e08b90cf11ba3d4caa388e4a19f2384867965711c62394c2b97dd30c22372867d4f72fb94a4e94990ceab1b546cc4288dcafbb5f74ac69657022e5322beed7dd11ba239404394152c4a347cae197dd11ca13bc0dd9906ab872384bf895c323b6045c87556258fae3d2447288dd282a5634b2b88e52fba021c277962511c65fc4ae18d3d23b612bc15895f720495896aa288e0ab1b563446e86492cae238cb1288e51a32600447288dd1ce63d4c0dd8de89ce75634739965711c65b74158951b29a6346446e864911ca5894c618c2f11c22cac9a5985727b637a412380872372045c27781c3047e07145e081e93082386478b99011bce3874a0794eb2b3a35fc434969d28321f6cbcc8f49325239241b8980332d964a6c948fcd1b7236d4cd35801a82a600447098572fe2476c043811725665092c00c0873001346646e88e51a32347c04191cd2dba546c76892b10fca1f6c7a493db2226352408b84ef03d1473647288dd0106630ca0a980111c24d2c8e6811727b64ef47605801a7b65512ac6d58d11ca6004472958d11ba020c68c8d1f1da2546c7e194d31c4e595c4718eed11ba020c7a995449ddb23849a58eed0e2e13bca03980f283250c425282b11e924eac747991f11be39240468f731bfa421494390ad10c23efac00c7d911ba1f94041980111ba020c9ed9544b0032384ae184ef26826074c00940e9f7f3efcaa0558d91ca5634b2b88e311ba511cc3392ab2b1a3f6cb2b90cf11c5619e46f88e12602619c24494eaa557630c46e558d91ba2394ac6803711ba4aacb2b999511c54aae95588e0ab1b1224ac69768a557595c4718d3d1c3213bc95595c305325fa2ac6c8e511ba1924b2b88e310ce4a4c15884a52b1a12940888d3d2dfe2382ac6d58d1f6a1f94a0a87db1f2a534c985960b2cae238c25288dd2b92238473f84ef0caa3ffca03876724c242146eb560b91be582c9a292290caa194c6f387672cde4b5c4708fc12be658ea7dacfb511c94c2e9858eed24522384ae488deab1b021c47182cf2b1a61344718ea71c32510c69790ccadff0ac428781232dfe10ec23c8d6f0311595eb2b8ef311ba192443f9571022e4edca7588e49de7237431f8ef3287a354cc288e1f29a64bc43fa90151efe23942999861278e1f94c99918729e656e2978cef311be53dca1e985129a621fc9788f1127b62374779968107ce59dcc2488e52f3661ec8c197ff256613bc7588fc5259e358c7a14d5391ba3bcca1e968129ee42ec4728d531b76643ca69904d11be5e6c7588ec09aa750f4c28579b91ca5054bcd50eb89de4acc87593bd284956e6471887f2b7153e60e394f89a9b35346a94f519ea26672a07d3db281d5dde9ed9776a3bb477446e52cba5962372943d28711b9555eaab88e6b0af2374c2b88e6ac4f4f6cb1353c783864f1aad0d3db2b4150de0e294369ea73d4c46e4fd3a7b63f4a898d1311f014f6e7a988dca6fb4df447354c9a992239a69ecd3d11cd3dce7b988e6a6974d2c4735669acd2239a747ce8f11cd48beaab88e69ce739cc4735445a88a239a788cf1111cd565eacb88e6a9f353e447358c3b186239ac8fd91f11cd59deb3b88e6a5274a4c473590fb21e239ab12d62511cd6326c6488e69cff39fc4735851b0a2239ab40d68111cd595eb2b88e69df33be44735573aae6239aa23d44711cd4dfe9bf88e6a09b41344734f959f2a239a789cf1311cd43c641288e69f871ebc47354d38f62239aa53c6a511cd436640488e6a253203c473532b9156239a8f3c82711cd4c2e35488e6b00323747a981c530015096277939ea337466ca125937ae86237447281c71bd15d0e7a988dcab2b4eac8cc4f7787aa3ddaa61d4c311cd53dea7b88dd2b2a239cba1951b0fa21ebc3d88159326e070c0e291870a66239498583d30772479c9959933010e56544739199127e44a486c94a728ae0e4ca698fc321e15d0ea7b88dd02b264dc0e181c5230e5654473974311c24d2c299922f27b640bc97798dd21424294c6484f32c8e209c412928b0912045cb3997e1088e112423f84252c72368493a927f2ed60f2ca9f8d7b2faa00c47cb957d2ff553debf094f711be1c6c2e98e3b290a53dc46f939d11c61c6c2e997492796372cac5548591be238c2c487f5290a43bc7028dea9c7721fc47154f791ca0cc446e88e5077253dc29991e6ab171c6c43f86492b1553de1d582e3330e23729cec8dd273a53dccc3539da8ae2392a7bd51b07560eb41a396472fe253dc47055c391ce203cbf8537da6fa5324430880f0f5e1ec4ae1537da992546cc4297dd11ca021c27781e92b2607140dd81c93082589c3d887af26fa5324a8d988511ca5f74ac981c5010e589c3d887af27560a4c939939d1c764a6c43396fb20624ffc3ba95409c773874c4b8e3b2a821dd442d537da7f6353c9be92b928821ec470e98bd1c765112a20d441288a219c81891db1c76215421285770eea4bb29bed7dd010e589c27796051c324df49748d6730c553263d388e32992070c73281c51b06239446e808703924ba40dd97dd1fc613cc0f48d67046a618a7f1c8e3299239946c18fe32696239446e808703921ec4bee98592df642a2c31c4ab29d242ecc31902f26fd532647297dd2b26) (ReplayFast.packedGroup 6 0x4d2c1ed970b009a62f47b08e1921f608e4c035851b0a2238a867d8b11c3a6074a07523591c2237c38f8fc329a648d486793452cd22374472922f29d223849a594d31f863c4c9ed84ef010e62c430c90fb1b0a379c1f3966f0232564c8be939f317a49cab34c8df268a6144471551191ba53dc47293db09de3f0cad094d3246a021c9178c012dba630c5aa8c2f163223849a58b2b2a2236149e781c92cd251dcc588e492ae6186487d902f12d62974845923326c24b1cb4a96d307b64274b8552c798da4b1ca7d8fe6aa0b5634a8250cfa68a433aa82c8dd2b422b7460098c316aa4f6c58c8d9916562f04a828f5111ba3004b9988e5010e48bc980970a9ea3296c845923314963d42ad0c8dd27b62394043922f11c24d2c27795a11c5242ec6c28115279e4df4a6481c91ace3e74c428e1d00964c34c5888df1d8e18749b18ebcb10b23749ed951b310a568408a94c911ca13bc04393cf038a07246b18d6b2f2a645c68d97b71b0a48bc85d88e1269649cc83e82931ff661dc9d993fb090243649968ec31c6e484499595cf1e0e1c4c9bf4d6791ba4f6c47280872b420454277951b322e346cbdb8d631ace35ac86093cf245e43b40b28e0b11ba23949ed84ef010e56849e781c9022a546cc8b8d1b2f6e358c6b38d85245e42ec8768165318623849a58e1d316218749fb90f921f614a411e896b0336126cb354e0ba4e60a4c7fd93b309020efc705923b0335568646e951b310a2394043962709de645cad0922f02ca61146d4951b308a56846e994f711be3c2c2e893bc9b53238ca748da911ca48bc47194e909560594c6180491a7262f4a21847b2ebd36a67688e19283236a49d582df009e219cc6590c4b08b2374472808709de1f94c224dd391ba374ca8d94f7245e2394277991702ca3f0cc6188e126963ba40ef98071c32612c3fa8f0b305a177c2f08619330d374ea8d8dd2a77b534cc284dd391ba4f6c47284ef322e48bc2448dd31da23864a0c93bd2b3a50ac8bd55a191ba48bc0b293db11ca021ca8d811709de645cb1395a11a4a47ac0f4952f256d53dea7b922eaa3f44a4a8f50a191ba021c7ff8293281d3d267a483d50fb959a6470934b2cd2239485290a1223248bc46e8e1d3186021cb1393f109e6476c943884921da4d1446f94371c2a0a4ca7793fb08f611ac23e9033049e10b4abc9594acd3237470e951b11ca48bc0439669250e589c9a288df286e607470a566991ba59a49179345263200fcbb4566991ba48bcb3488e311ca021c70e970b11bd59a643f9668b187630c47090f111ba64dcc6188e111be623c47188e5010e4a4c69e83db2a364982878d0f12fe14a4e9178e1d2e15630ec61922f311e4a4c471588fb18643c4c4758c391ba64dc47298c311be13bc043922f27b637a489b88e12696636c46e80872eee48bac6dd8db2752546cb1192cb3192363ac6dc8dd11ca13bcc8b8087326e630cc6d93db226e238438b934b022e07a447188df1d624ea4bff8db52c0a61748a290fb0bae1864c584db591ba64dc46f88e509de645c758808724c2432c6db8db51b72175c2c39780a597239419b96232595636e46e88e5245e64dc46f808726025c2a6c7cd8f31b660aa930c8dd326e237c472926111c21c5c9a598c309de021cc8b98451c32601c11c947721f61864a9898b10f724692b85d6272e15433eab998b0b097612c46e5937b26e433aa5bd937296d43c6c9b90f0b36b64dccda5293b26e4a4ac28d93730a14df6c9b937ca99364dca644d3db26e34f2a61d93729854d2ec9b934aacd364dcb345119b26e44627f3d9371fcd630ec9b98c2b19364dcc6457f1b26e5fc277cd9371df155cec9b95729d2764dc74954fbb26e53ec473537fb26e4dfac58d93731613c4ec9b8f129f8764dc7e14de7b26e379ab6ed9372db9534ec9b94d2a94f64dca535211b26e484286cd93721b144a6c9b9128a65764dc9954ec3b26e3b0a852d93721494286c9b90a0b30f07240dd9056a85700c446e4d8f891260ac0868d8ea13b237c026909c9b1700fc6c550cf8ba6433a965c8e5259648ba8f3c8e5250e48baba1c8dd11ca021c91797692eee00dcbac584b91be09a4c25522f91ba23949179743038e37a2878d0f123ce50aa917d22f11ba661c01b93db282a2394043955b022e13bcace95a1281e3f1c6a781e8b30f4f6ca0a88dd11ca021c08b84ef2b42503ccc38fd31ad6359c47195571eb621fcc3b97df030d661e47288dd27b6045c27794152ab6661c04395a1281e5674a0c954511c24d2cc2091991c462cac0f48d4f185e62145e08b191b32300470c9255233656cc46e932929a651149a28de6ab67237c46e8e1901ce56ca8cdcacb23363a6456e91312aae63bcb948c6d24664504b9a88dd1d6256cab9ac8df14b64ca4b9a96dd29a666247a58c0f2b2e3d9ca81924d14964a32c20cde930823654cda98c930ed5056472941511ca48bca2b88dd010e4f6caa288e1269637a40e4811709de07a4c4b80311c3a3f848ed91e71bce62c488687d91a46432c46f8de301ce5814a3b54158fca4772aadd22f2ab566d66f4808703925514cda9118a85750ac867555b91ca0cc446e88e527b637a40dd88e12696072427780872a36556cc6491e721e2348ca0a930511be4c94018934122f60d3cbe98eb0a64b237447293db1bd2070c9f85415a7b6)) (q (ReplayFast.packedGroup 4 0x237491788e531863be4199975b039223847ff939b1dba093c68b93f1230e021c6908eb12ffe480cad0934b31924b2c71388dd21da4fc404395a111c24d2c6958d271e9244347bc8d7d1c920ddc1bc905724fe4f32713cf971c32389cc038d8b325a3f544338f869df32374472922f1a423ac4ad088e126963be4baf8f7722326072bafc8e51ffe48bcc61939b2ebe349c8bd4ef991ba23940438d211d625ffcad08f491df253bc4724ef991ba23947ff8d17230e48bcc6180871a423ac4bff939b2ebe3e5c70c8fd51df254c27bbd8c3039211f4126518791ba48bc47291871eed345e46e922f11ca630c68b81c32eb5348691788e51a423474bac5203a4062372ad0d5a127b62c6456e8e4f31862d5491a96bd253a36649ac98eea46b48d4472922f250e534c7e19129246a2394917951b11c653a4ba15129a252395c43f8e8aae872374ba1977711ca021cb13922f02b250ac936577791ba239491780872eed5d0e6909742a8572374a1580372f5e386291ad23511ba568447296dd2a0a59c4c618b5527b62c6456e99971cbe021c7b3922f1802303c470958d1782540cbe190cf2ae662c470e970b2a3e238a867c8dd11ca13bc7ff8087245e433ca7b8c2f299a3a44a8894d31b6e614446e88e10c32529c47284ef2a36645c7588087245e) (q (ReplayFast.packedGroup 3 0x239404384ef039207ac99481792191530ea618e1f05264774a0759b591ba4f6cad088e5336a479a88cc8dd223256849ed88e1269623949178087296e13bc9e78d6b1ac63444c648f432b3152de46e93db11ca021c88c95a1296e13cca7c93cea96f2384ad094b71d25446646e88e527b644640e48de8a233237488c95a1318623849a5922f2bbe13cc8528533124e23940438d211d625ffc7a4910d2c4e3e5c70c93df29ea5d4ab13c8dd11ca021cb1391db1ffe503c9f890a123525064768836d1ef234b4865511991ba239404395a1318623849a59119245e577c2798d211d623ffcc0e8d2722f56076c0e940eb187) (ReplayFast.packedGroup 1 0x239488c88dd27b6021c0dd9612a233237488c88df2b4223849a588e5010e4ca427799b5268a4064a6188dd2232237cad099b527b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800081024000000800010000000000000a0008000001820200004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800081024000000800010000000000000a0008000001820200004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800081024000000800010000000000000a0008000001820200004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 45, 53, 59, 60, 87, 101, 103, 156, 175, 202, 205, 212, 219, 235, 250] 0x4000800081024000000800010000000000000a0008000001820200004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j15.mp hpred)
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
