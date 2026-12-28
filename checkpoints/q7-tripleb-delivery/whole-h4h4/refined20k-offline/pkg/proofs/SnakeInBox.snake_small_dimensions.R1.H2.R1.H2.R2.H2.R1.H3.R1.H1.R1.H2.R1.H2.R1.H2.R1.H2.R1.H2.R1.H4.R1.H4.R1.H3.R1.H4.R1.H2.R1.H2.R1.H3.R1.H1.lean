import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1da3a4728a5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xc0d7a2f2)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762744d893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x12d8aa)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x2023c4768d1)) (.fork (leaf 0x19a2744688b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xdd5b324a)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de33c5788f)) (.fork (leaf 0x14e29451883) (leaf 0x15687c))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x10e615428)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfe1ec3985b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x122814)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x620bc1682b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1035ff3fc)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1aa2644a893) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe7dc8250)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1be36c6b8d3)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x11a62d26e)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 4 6 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 12 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 15 7 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xee1cc33857) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xc7d8830e)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1422744d895) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xfe5f525e)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x12223c46889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe2dbe37a)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x63e))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x11462126a)) (leaf 0x1f23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e23bc758cf)) (.fork (leaf 0x18624c41803) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x124818)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xee19c2b847)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10960b414)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x2023fc60881)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xb615429843) (leaf 0xeedd63aa)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb7d68236)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xf61d439863) (leaf 0x12263d272)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(finish h)⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 57 [58, 61, 49] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xea1cc2a835) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xc4581300)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x19222424809)) (.fork (leaf 0x1b627c4d893) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfb5ef25c)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19e2bc4888f) (leaf 0x146685286))) (.fork (.fork (leaf 0x10c147) (leaf 0xe05b924c)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1da394568a5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11161b434)) (leaf 0x1ee35c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x123816)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17e2844f897) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x106605262)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1aa2744a815) (leaf 0x1478de))) (.fork (.fork (leaf 0xe214426811) (leaf 0xeb5cf252)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x11a804)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x11e635270)) (leaf 0x1c23746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 27 6 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 16 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1021e42c839) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xcbd9031e)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1422744681d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x130830)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16625449883) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1288a0)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1de39c678c7)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x116e2626c)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1de3ac7386f)) (.fork (leaf 0x11e23445883) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x12589a)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023c440871)) (.fork (leaf 0x1822844f891) (leaf 0x1548f8))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x10c611266)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x6704e)) (.fork (leaf 0x1b22844c889) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x12c828)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xbcd722e2)) (leaf 0x17e2c4578ab)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x125e44274)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 29 3 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 33 5 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xf21d439855) (leaf 0x12be50278))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xc2d7e23c)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x18620c21803)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf8dea25a)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x15e2444788b) (leaf 0x144e82286))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xdf5b724c)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15787e))) (.fork (.fork (leaf 0x10218428821) (leaf 0x110619268)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd1d9c244)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x150870))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1318b2)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16a2744c895) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe95cb252)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0xb1d5c2b6)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x11c63126e)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(inc h 5 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 9 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 16 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfe1dc33837) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xc9d8c240)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ba2844e895) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xff5f73ec)) (leaf 0x1be33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14224446889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe3dc037e)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba354668c5)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x11562326a)) (leaf 0x1ba36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e23bc678af)) (.fork (leaf 0x19224444809) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd8daa248)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xee1cc2b853)) (.fork (leaf 0x1822844f89d) (leaf 0x1538f6))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x10a60d418)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x7)) (.fork (leaf 0x1b22644b889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf0dda256)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb9d6c236)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x13a8c4)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce31c53867)) (.fork (leaf 0xf21dc39857) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xc658523e)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x7a0d40e815)) (.fork (leaf 0x17627c4d81b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xfc5f13e0)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x147e88288))) (.fork (.fork (leaf 0xd212423809) (leaf 0x12781e)) (leaf 0x17a2ec4e83d))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x17a2ec568ab)) (.fork (leaf 0x16e2a4538a3) (leaf 0x2b9))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1358ba)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x12622c41803) (leaf 0x13be70280))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xd55a3246)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1722d41c835)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x10760740c)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x2023fc7b8df)) (.fork (leaf 0x16e27c4c897) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xae15429843) (leaf 0xed5d3254)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb5d64234)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1021c428831) (leaf 0x139842)) (leaf 0x1c237c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da3ac658ab)) (.fork (leaf 0xfa1ec3585b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xcdd94242)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2744a88d) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1025fd3f8)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1a626c49883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xe6dc6250)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1be36c678cb)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x11862926c)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xdc5b124a)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1422744c821) (leaf 0x1558fa))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x10d613424)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x610a212422843084)) (.fork (leaf 0x13e2744d88b) (leaf 0x14a864))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf4de2258)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x11d88a)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x13b8c6)) (leaf 0x2023846e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(inc h 29 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 12 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13c848))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x11e80c)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x12620c09803)) (.fork (leaf 0x1762744d88b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xf7de825a)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x19a2b44688b) (leaf 0x1438d6))) (.fork (.fork (leaf 0x102145) (leaf 0x12681c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1662ac51883) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1348b8)) (leaf 0x1b235c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xd0d9a244)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xda1ac1682b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x103e003fe)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1aa2744a893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x129822)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xb0d5a2b2)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x11b62f26e)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 13 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xee1cc2b837) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x120810)) (leaf 0x1161b1))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfedf63ea)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16224447889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe35bf37c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x17e2ec5b8b3)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x114e2226a)) (leaf 0x1be3746d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13224444809) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xd7da8248)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xb215c2a853)) (.fork (leaf 0x14227c4e899) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x109e0c416)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x5)) (.fork (leaf 0x13225c4a889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xb615429813) (leaf 0x12b8a6)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb8d6a236)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x12363f272)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 7 0 (by decide))⟩,(bitC h 23 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 22 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 28 6 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee39c638a7)) (.fork (leaf 0xf21d42a835) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x11f80e)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x13a2340e80d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xfbdf025c)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19e27c4788b) (leaf 0x144858))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe0dba24c)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1de39c578a7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x2b5))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x111e1c436)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd45a1246)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x106e0640a)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x2023f4768dd)) (.fork (leaf 0x16e2644b893) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12a8a4)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xb4d62234)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x11f637270)) (leaf 0x1ba3544e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 24 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f23a472869)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13f84e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x121892)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1422741081d)) (.fork (leaf 0x17a2844e81d) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x101dfc260)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1a625c49883) (leaf 0x14c691520))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xe65c5250)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1a233c668cb)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x11762744c)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15623445883) (leaf 0x14167b284))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xdbdb024a)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x2023f44087d)) (.fork (leaf 0x1822844e899) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10ce12422)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x79072)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xf3de0258)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xbdd742e6)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x126e46274)) (leaf 0x2023846f8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 23 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(prev h 29 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 3 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 33 7 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1d439855) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xc357f2fc)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1322240c809)) (.fork (leaf 0x1b62744d81b) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12e8ac)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x15e27c4888f) (leaf 0x145683286))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xdfdb824c)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x110e1a268)) (leaf 0x1ee37c6b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e23b4758e5)) (.fork (leaf 0xf61cc3583b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xd259d338)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1622bc1882f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x105e04262)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1aa2d44c895) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc214426811) (leaf 0xea5cd252)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xb2d5e2ba)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x1388c0)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(prev h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 16 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d239c728a9)) (.fork (leaf 0xee19c2b837) (leaf 0x13466127c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xcad8e240)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17a2844e88d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xffdf83ee)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1a228448889) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xe45c1380)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3946a8c5)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x13683c)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1de3ac738cf)) (.fork (leaf 0x19226444809) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd9dac248)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xee1cc33863)) (.fork (leaf 0x14227c4e821) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x10ae0e41a)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x4f01e)) (.fork (leaf 0x1722644a889) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xf1ddc256)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xbbd702de)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x125643274)) (leaf 0x1fe37c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 3 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf21dc2b837) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xc758723e)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x13a2540e815)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xfcdf23e2)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23d4798e5)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x148689510))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe25bd24e)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x113e2026a)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x18622c41803) (leaf 0x141852))) (.fork (.fork (leaf 0x10ca17) (leaf 0xd5da4346)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x20230440841)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x108e0a264)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023fc778bf)) (.fork (leaf 0x16e27c4b893) (leaf 0x148860))) (.fork (.fork (leaf 0xae15429813) (leaf 0xee5d5254)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb6d66234)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xee1d439863) (leaf 0x12163b272)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1da3ac5586b)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xced96242)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x102dfe3fa)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x13a2644a893) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe75c7250)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ba36c6a8d3)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13783e)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1de39c678af)) (.fork (leaf 0x19a2444688b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xdcdb224a)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1c22844e891) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x10de14426)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x640a813024043084)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xf5de4258)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xbfd782ee)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x128e4a276)) (leaf 0x1ea3b4748e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 12 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 4 4 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 34 4 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xc157b2f4)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x11620c05803)) (.fork (leaf 0x1b62744d893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xb215422815) (leaf 0xf75e725a)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ee3d479873)) (.fork (leaf 0x13a2344580d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xdd5b3364)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba3544e895)) (.fork (leaf 0x16629c51883) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x134838)) (leaf 0x1be3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x122894)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x103e00260)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16a2744a893) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe7dc838e)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x11ae2e26e)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 4 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 12 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 15 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xee1cc33837) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc8589310)) (leaf 0x3603c0600b11582a048030))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ba2744d895) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xfedf625e)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14224447889) (leaf 0x14968b288))) (.fork (.fork (leaf 0xb613425843) (leaf 0xe35bf24e)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x114621440)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e23bc758af)) (.fork (leaf 0x18628c41803) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x124898)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xda1ac2684b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x109e0c264)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x2023f460881)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12b826)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xb8569236)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x122e3e272)) (leaf 0x1fe37c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 6 7 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ea1d439835) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xc4d82302)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17627c4d88b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xfb5ef3dc)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15e27c4788b) (leaf 0x146685508))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe05b9370)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2b3))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x111e1c268)) (leaf 0x1ae31c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1da3ac728cd)) (.fork (leaf 0x102a03) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x123896)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xea1cc1a833)) (.fork (leaf 0x14227c4781f) (leaf 0x151872))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x106e06262)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13e2644b893) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x12a824)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xb4561234)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x11ee36270)) (leaf 0x1fa3746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 27 7 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e23a472869)) (.fork (leaf 0xfa1ec3986b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x121812)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1308b0)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16625c49883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe5dc4250)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee39c6b8c7)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x11762726c)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x13623445883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xdb5af24a)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x2023e440879)) (.fork (leaf 0x1c22844f891) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x10ce12266)) (leaf 0x1ea3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x6a054)) (.fork (leaf 0x1b22e44c889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x12c8a8)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xbd5732e4)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x126645274)) (leaf 0x2023846f8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 29 4 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 3 6 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 33 6 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf21d439835) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xc357f23c)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x12222408809)) (.fork (leaf 0x1762744d81b) (leaf 0x14b866))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xf95eb25a)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x19e2444788b) (leaf 0x144e82502))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xdf5b736c)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x110619430)) (leaf 0x1be35c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xf61cc3585b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd1d9c336)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1622b41882d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x105603262)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1aa2744c895) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe9dcc252)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xb255d2b8)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x138840)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 27 4 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 16 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d239c728c9)) (.fork (leaf 0xfe1dc2b837) (leaf 0x133e604be))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xca58d240)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1422744a81d) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xffdf825e)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16228448889) (leaf 0x14585a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xe45c124e)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1da394668c5)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x115623444)) (leaf 0x1be36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x15226444809) (leaf 0x13f677282))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xd95ab248)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x20238440861)) (.fork (leaf 0x1c22844f89d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x10ae0e264)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x87)) (.fork (leaf 0x1422644a889) (leaf 0x1498e2))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xf15db256)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xba56d236)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x124e42274)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 22 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 2 7 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf21dc39837) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xc6d8623e)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xba1540e815)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14c868))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xfcdf225c)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19e2bc4780f) (leaf 0x148689288))) (.fork (.fork (leaf 0xa212422809) (leaf 0x12789e)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x2bb))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x11361f26a)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14622c41803) (leaf 0x13be704de))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xd5da4246)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1328b4)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xeddd4254)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb6565234)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1398c2)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da3ac6586b)) (.fork (leaf 0xfa1ec3583b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xce595242)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x15a29416825)) (.fork (leaf 0x17a2744a81d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x102dfe260)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe6dc638a)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1de3ac678cb)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x118e2a26c)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fe3bc738af)) (.fork (leaf 0x13a2444688b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xdc5b1360)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822844e891) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x10de14266)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x2402803004003004)) (.fork (leaf 0x17627c4e89b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf55e3258)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xbf57723a)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x128649276)) (leaf 0x2023846c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 29 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 12 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 4 3 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 34 3 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x11e88c)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x14620c11803)) (.fork (leaf 0x1b62744d88b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xea15422815) (leaf 0xf85e925a)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15a2744888d) (leaf 0x144681286))) (.fork (.fork (leaf 0xae12423843) (leaf 0xdedb624c)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1be35c4f897)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x10fe18268)) (leaf 0x1be35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfe1ec3583b) (leaf 0x140850))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xd159b244)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x131832)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1298a2)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xb155b2b4)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11be3026e)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x120890)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xee15c1b817)) (.fork (leaf 0x17a2844e895) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xff5f725e)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1a224447889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe3dc024e)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x114e22442)) (leaf 0x1be3746d8cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e23bc738af)) (.fork (leaf 0x15224444809) (leaf 0x13e675282))) (.fork (.fork (leaf 0x10210418821) (leaf 0xd85a9248)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xea1cc2a853)) (.fork (leaf 0x14227c4e891) (leaf 0x153876))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x10a60d264)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x85)) (.fork (leaf 0x1422644b889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf05d9256)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb956b236)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x13a844)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [110, 111, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee39c63867)) (.fork (leaf 0xfa1d42a835) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x11f88e)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xda1341680d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfbdf03de)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe0dba372)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x2b7))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x13583a)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd4da2246)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xf61cc1d833)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x107607262)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae2644b893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xecdd2254)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb5563234)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x11fe38270)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1de3b47586b)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xcd593242)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x14227c1081f)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1025fd260)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16626c49883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xe65c5388)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da3ac668cb)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x117e2826c)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1de3ac678af)) (.fork (leaf 0x15626c45883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdbdb035e)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x2023fc4087f)) (.fork (leaf 0x1c22844e899) (leaf 0x15587a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x10d613266)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x2102202402803004)) (.fork (leaf 0x13e2744d893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xf45e1258)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x11d80a)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x13b846)) (leaf 0x2023846e8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 23 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(inc h 29 5 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfa1d439835) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xc3d802fe)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x15222414809)) (.fork (leaf 0x17627c4d893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xfadee25c)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e634c59873)) (.fork (leaf 0x19e27c4888f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x101147) (leaf 0xdfdb836e)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11161b268)) (leaf 0x1ee37c6b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e23b4758ad)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xd2d9e33a)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x720dc1a833)) (.fork (leaf 0x14227c4d897) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x105e04406)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xeadce252)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xb355f2bc)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x11de34270)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(prev h 5 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d239c72869)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xcb58f240)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ba2844e88d) (leaf 0x168eca592))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1005f93f0)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1a22c448889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x128820)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1be35c678c7)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x1368bc)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de3ac738af)) (.fork (leaf 0x1922a444809) (leaf 0x142854))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x12581a)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xf61cc35863)) (.fork (leaf 0x1822844f899) (leaf 0x154878))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1338b6)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x5d03a)) (.fork (leaf 0x1b22644a889) (leaf 0x159eac292))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xf25dd256)) (leaf 0x19e31c61847))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xbc5712e0)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x125643484)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 3 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(prev h 33 4 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1dc39857) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xc758730c)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xea1541a815)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12f82e)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23d4798b5)) (.fork (leaf 0x11518f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe2dbe24e)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1de3ac578ab)) (.fork (leaf 0x16e2bc538a3) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x113e2043e)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e23bc758e7)) (.fork (leaf 0x14624c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xd65a5348)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xba15426845)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x152874))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x10960b264)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xee5d53a8)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x11b806)) (leaf 0x17a2b4558a5)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x121e3c272)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xfe1ec3986b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xcf597242)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xee19c1b827)) (.fork (leaf 0x1ba2744681d) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1035ff260)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16a2644a893) (leaf 0x14685c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe75c738c)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ea3cc6a8d3)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1378be)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fe3bc678af)) (.fork (leaf 0x15a2744688b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xdcdb2362)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x14227448821) (leaf 0x185703604))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x10e615266)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13e2744d81b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x12d82a)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xc05792f0)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12964b276)) (leaf 0x1da3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 15 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 4 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 34 5 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23ca10ec21d11dd27263b886410a0612ea4e3c7650fba1eea4e2c76f0a49089e4778251044d26de11388ee93030ffc47a497b8f9a14242a14911855a24422c5c5730c6a162c2c349779152224a4bac5a10c0525ce0cb822692e3089c4ab822092d70ccc197852892bb257447f818f02fe18124aec183032a18124acc331083a0c8a49fc5b7121d24ee2f98879117a237a44fc8f5113e22d449a47338e5e26c43994935912e23d2496c42307f51f5e3eb87df12011e6e3cb879a85f71f143df890085f30be417d8522923b12dc3bd879b8f361542488c2a50a45243e2d085868c1b18344ca8606921b03a40758528921725643244909884a0fea483c3fb120b0bd41798522920707bc49f81ea8e631cc447844b791e61ddc25b877a85c30b94170852285cf0ba417385228f0b1d343c248fd9b223682364c6c917c923ee3648be291f31b245f048f78d922f7a475c6c917b9142e2858afc91d3142c57d48e78a162be2472c50b15ed238e2858af48cbf197c57748e18cbe2bb246ec65f15d5236e32f8ae891b3197c573466b8cd62b42469c66b159d23463358acc919b19ac56548ab8cd62b22432c0d51581213e3668a6a8ff71b3453447f98d9a299a3fac6cd14c91fce3368a488fe31b0451c47eb8d8228da3edc6c514551b3e3628a288ccb286c367866514191f4e3678a08851b23a4146428391ca0a0a097c8e9025d1ea63d989b90f6d1e9e45484cf0c911e36460878b8de6206a3c4c8c111211e1e3b287858fba1ec23b9c60d1302182a3aac2ef0a451d4e2cd860a8e032fdc5fc86f58dea23c2364cbd90b022f6a023c8ed01ba011c07146bf8a121ec2028c2bd00a20b1233ac2d9065e0a1c19344d19482290c03ac4d100ea23ca335cac50ae62b1a32fcae30b4e2b92312cad312762b52311caff02a22c02285caf10b562bca05fc50b017e23ba300cab1155e24d454240d581aa2aac54d40d58df203542fec6cd14da1b2c52f86c9149e1b0451f86250c46197c33586750c0217f46cf8d9d139d17f62fe89dc8c0318044f546758cea27d2335c66b1405197e32f8a128c47188c51146258d7e28c206ac6cd0d9619b436086c515022a0c5378a7114d6296c52e8a51149628e451580d508bb19943128a0b141a281c4fd845d13f1035650d8a1501aa23b237cc6cd0d9619b454a8a97150a1b4c53e8a6b14ba1b8e5248a41123a290a369ca8514de24b453846cf8d9e27dc2b789f88d9f18944fd46cd94c216a453146cb8cda1b24526466d8d961b3433686650c4a287450f8a171416283450389fb08b627e2366c6c514591b2e3608a3a8d931b2436286bf145d1b263608a3c8d8b28942c28a268d8328cc2b88a348d7f188c3368a208c47197c3118a108cbf19ac32f8a008cd719d433589f28ceb19d435f8d9d1b36273235fc5fd13b519d630089e88cdb188c3328a0e8c47197c31189fe8cbf19ac32f89f08cd719ac3368d9b1b32272a336c5fd13b119ae30089e68ccb188c31289fc8c47197c31189ee8cbf197c3328d991b2e2722332c5fd13ad197e30089e48c4b188c4f686250cbe36546c989c48cbf17f44e946258c022782311c6230c4a365c6ca89c68c4b17f44ea462393c6180647489de8bfb23944e845f3801225dc00545e7801225d400545e1801225cc00545df801225c400545b3801225ac00545b1801225740054005800a244400345ab800a243c00345a9800a24340034585800a242c00345818002242400145738002241c001457180022414001456f8002240c001455191d6239c47e452991d2239447d452591ce23ac47c452391ca23a447b44f591ba002a279c8db001513c646c800a89db234400544eb8ff6002a272c7f50015138e3f9800a896f1c0400344b18df2001a257c6cf000512a63668002894f1b2c00144a58d92000a250c6c10015127e2d98006893b16c400344778b52001a23ac585000511ce2c0800288e313cc003446f89e2001a236c4ed000d11ae25b800288d312bc00344678952001a232c4a7000d118e252800688c311dc001445f88ea000a22ec4730005116e238800288b3001c23780048863001c2368004884f001c235800487bb001c234800487b3001c2338004870f001c2328004869f000c2318000853f000c2308000853b000c22f80008537000c22e80008533000c22d8000852f000c22c8000852b10c4004429387b2002213ac387001109c614f800484df0a74002426d85360012135c2990009099614b800484c70a54002425f852600120bac271000104f61378000827709ac000413984ca002209bc263001104d612f8008826704f4002411182760012087c1390009043609b8004821304d400240c782660012062c1110001026e08780008133043400040978212000204ac09b0009024e04c80048123025c002408f812a0012046c0930009022e04880048113023c0024061811a001202ec08b00090166044800480af0164002405580ae0012029c055000901460298004809f0144002404d809e0012025c04d000901260258004808f01240024027808e0012012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x39204ec5a9013935ce20188f487f70fec47a430f861e23ca6b8c5810da1179e39588f088ab179c22a4d6f8cfe23ba33dc67b11dd1de63bc88f292771f8c49d412f8b4e04ba13bc58104ed1dee3bd88f28e671ccc4784d6b8e6a23c2396c72d11e116ce39788f0822715cc089430d861a23ca188c31111e50c4e18988f2862f0c5c479438b8b660e2a18ac31511e50a862b88062805715bc0154005800a0a8209fc5ab027d0f6e2ef83da8b0f15cc2c348d78bce235a44ac89511e935a62f988de9acf224447a46818d0223ba44cc89911e9359644988f481bf037c47640dd81ba23b21fec3fd11e9358e11188ee844b0894477497192e223ba6b0c57109751a0e34188ee9abf19f44774abb8cf223ba22bc5f308ad291e4688a471572180455d88ed15362a7c54487f114de02fc5384d4b832e352612582289a8323bc33d899d0cfd34fe4778693143d34de3e38d358a121ea266fc0bb016e148a66ec8ed04aa011406e4619966218645994c158be6111c22b40e381c623b2609c56f0e12125c23c4a198c221d4a50aca1514312bee3fc8aa295e72bec6b24a4595f6358a268c4d1148929565798a54980f00e402b82be85570a9c1558c058f3220fa5fcc08504aa07925fbc84d10a227523bfc6df0efd21c669f88711a8119765c1865d17091e7664a879d192d283e3e68a0f0f661c3c292426d857a09b415f4be58c42064c2a88bbf800a14a25decbbf049e2ef25c8cb8f17222e0c5c28b7712b7256c5b7473f988e1cfc62442f985f2101a5f1c0bd089e08a25f0c2fb0f6d2f7e43b8a3d107d1e6643b88f08f2b1e643ca8900925b24b447a4bdd810a10b40f246b391de053c11682248b9317042e48524849f1acc12788ee97b723bc11989fe837306ec0dc852292a3254447a4bd98b4a180a5e6c14f13fd2c2e2ec85db0a492c262b78478951f17542e6852494871d6c3ab852490cb0cc419688fe81ab1ed44de87b081972a3c56e850b0cbe295c570866b1612219406a866d0d961b345608ac30da6032c290ca711562148452140cb949229745858a6f155e294406588ec961729ac52c8a6914fe2a4454d8aa690cb188c53c8865151b18045464b0990ca18043f98a91155203545614add8bba2c2a547cb1d16362a3c312c62516192a3e52b8a7b95ba23844748a758bba2c2252bc8d314ae1f6e3fc8aa90fb61fcc5494a57957e291e3fc8aa315351fe63ed8a8f151a1b4c3f8c66514e91f6e332862314f519963fc8a57148e1fc43ed8a150cc9291e2688a4694af2bcc52b4a15942a126c50b4bcb979616c45e64b37980a00146034b0198261c7c60a4aff91da33441c28cce95fb34d41e78d3695f735842098d5e909f36042f38d828ff736242f98d8a8fe7188c53f884f15e61b2c52d46238ff6188c26887f28c472bcc52c45dd95fe188c47785dd16012be603887c711e52bde4e285250e221ec257ac8f50c8227144484af394a2021c5294af1955e2ac42bf85790aa12bbe6208c5715db30d461e4aeb80d6018a574c8f305b209f418b4ae791ea225c44c876f0c812b962a885a90a512b8e47a88a50c5a225a4ddc8f50eb2299a420c84713762102422c8551089193e2d380870c9e0792568c9750a492b3e303847708d215423bec8f30eea26fc3be47758eea23ca23bc60308ee181a566c2d5059614a2565c3cf00a12b2601c82d5057d2b162168ac5158f15f403e8528958b04945184a978326059254ac1eb03ca0434097475585d61d524cfc841133e2122200c40111e9229e18f82650649171e0a783c702d105460a885c711dd104e453841311e929b60cc819b0a45299e451889894cb0efc1e188fe94c723fc12381f303d5298648f81de94bf051c527c11b02fa05b2526c1f50236078201bc90d0a5200dc0644a418256079251fc19b00c528f638987190a4928ee05480ad0a4528de1cc83970a4528d61e083c511fd28ce479877b135a1df23bbc77711e528c60fa81ec8afb07940f5810d0af707dc29445778af615f44804575905a20a4413882b0aa215d42bb8900945f346c4178d1c945b1e7c3d185509233076c48c81de945323bc128814312e1289e3ec87e31201126e24d88f0944b0a2419f832093b310944ec4a238ee214743d84a21821214a24e2c7711389287e47785bf0c8619ea50ec44d11de142434985b90d6619f2509c70b0a49283e3b78a0e9423359c2178d68941f1c2c3d94a0d8a061dc43d94a0b8d2619ea504cb371699280e5c181fb1709039607288ec94031dfc47949d5916e27524e4c4bd139127963e689e493ff087c47749b1903a26c441049fd8b7e27ee2c6858693f3168440d49f79a92177c6a5495592aa087a4fac8ef0492274a19acc95066a325a4f9c2db07fd27c616d840081c323b449080e093df31ac64049ed99ba16cc66f49eb90ee212a4f1cd6b13c527a61c683fa93cf1bb440f49e58a121c143da45e18bc235d24f1c5e11ae516de41488271201162e2db85a10b15278645e88b512012546202895307f50886477822112a208724efc41113bb067420049db8c5e161a30bc4110801184e3098617120127660ce84068bc335bc2f08d7093af19143218524939f1db44e749d5917e2402320c6410c7e14924e9c8ef036208724e8c5bd1095273e3b58524939b1bac39549b591e21cb44da872a93970884477491d923a) (ReplayFast.packedGroup 6 0x69420883fc98ef133c34e854298eb175c5ed4c738d263132636c42d025a2fe2635c8ed017a092c06e4c658d1616fc34242818dc20a044794c618f821f3c2db46db8db61b4262dc3c700760af262cc1e9127a07aa627c525184a2c22626c5b90d0913b62768900989723d42128950988b174c0a78aba988723d421289de93332aec4cc8d6e987721f45ec4c3789022c22618c23f045a35ba613c1f502462eca612c5cf0b961492611c14b0a45307e1bf80a506c130761248228959f179c2d984b1159d16fe2e185bf0a49306e17780ab00cd306608c81410225305e2e88877107d30460fb807d03d12cde47984c711662cda533ccdf14cd27ee2df89fa966f23cc36f8b3697df1b5c6b84be5884a10bc6b34bc5905620b42a84bbd83022eee01c8404976b247c18a4bb383da249c0f74bb18822104c6b24ba38b8a21544254b9f8db21b425cec27d04ed2e6e479841100d60c3a4efc9df11e92e2e47a842507f62e260db81b50a452e1e0be818112d52dd61ca83930a4525060b2894102cd2dce0be81810a512dc605e8a6786fe0d82033c08300ce299a5b0c23b16bf04640b34b5d91ea228c6b24b4f8062056c0154b4d8dd635c25a5c71d0f612ce63e4837711e52cde47987c30eed2cd647785cf0a3e2aea594cd1f17792c9667d8d10964733ec6864b2199de33145e24b13993632ba588cc7519112c3e6268c629607309461c4b0196422c0257ecb8917392bce5c48ba295b3298c5b94ad796be2dca55bcb5f16f1238e4718b4c8bbb17745944ab596222ca2559c5dd16452a865888b22953f2a8454f8bb319e12a865dd8cfc953f2a745e28bb1198d2a765438b9b19612a1e47b8b87193923de47b8b71191523de47b8b5d18ed23de4758b4b18c923ae4758b37189d23ae3808b3518751c0638088f715b223ac5f747018e02309a47bca8711ee2c3c5da4a87950e2c0c5cf4a8794ee2bf45c54a7794c62b5c5ba4a6394c62ad45b04a6391c62acc5a7495392a6103c2058a6291c723644718b3891b3177446c8b248bbb22ac2ee8b1280c715c40548069035e018a4fec2d50e8a1d2c1658ae493b718740c58be49393172c2b985a10b1e276a229c57109aa272212ec5730c8627f2098c25d02610a1622982848ccb199453b48cd8cca2a7c4668a9d156d22ae33288ab150e2a824fbc9f715e52f4e4fb8bd297972f2c5e94c0f9a32349a606cd171a4d302e67b8d08981333dc6834c0399762ee2600cc9119512ffe6498ca697fb32446534bfb98d6320a5facc6d19012fce6218c589757311462d4ba9960e30c2364cba90d912e4e5d586c897032e045c94b7f96fe2e4a5cacb8117292dae5ab8b6a96b32d645b640cb81962d125f8c0cb168529de54f88aa8ccb2fc43328a7697e329cc54547fb9af21fea5f6cd770ff52fae6bc8d7c97af35dc6be4a47948e2cb252bca471655032e52380cb165d23964728b14948f2f5c53a88e911c2291c52b8ade97af239458c4bd591ca2c5a3fdcd7b0ff517866b685e095e735745794bd39ab62bca522cd5914892f3e6ab8a4493ef34cc4fb4bcb9a6227da5e4cd2f17ad2f066968bd6977b34ac5ea4bbb976633b25dccccd17a52ede6658bc895ff33244f68aff19ad27b64f68ce497672ec45d98cc315fe334a5d9c9ed19c12ec66568b9b99322e1e6438b7198e62d766308b4b98962cde61b8b358e02308a583cbf5160d2c165f98b0495b72fc456d4b0197da2b62380c8eb16022cd45f5870117f52cd659b8c0896032c0460b46c997761b2247dcbb911f523e65db88f896432ecc47b48eb961e23ac5908bb1177a2f02590cbcb179d2c3e5cd8b03970e2bf65b88ad796ba2ad65a58ab3966a238e59088d98bba2c3a455cab51199177654e85dd11c6236456b8ab3115517762ee8b02953b2a74543ca73150d23f65038d92909f28146c947fb91fa1fec4278d868ff71fec6c748fd91fa2bf44278d8495fb1fec6c649f793ee351c57e8d3c93ef27dc6a84bd797ae351457e8d3a97af27dc6a74bd597aa350c57e8d3897ab27dc6a64bd397a22bfc66d4bd193da33a25e4cbc715fe33625e3c9ed19cd2f165e18aff19a92f0e4f68ce2960f2c1c5e1870118052f0e59b8c10960f2c0460f4b05960a2c1c3808c00960f2cdc6074b059602307256dcadb160a1c045ff4b05966e303256dcb0118352b6656c8adb0e022ff256dcb3718152b665808c188d931b2456c8bbd17912b665e58bd691f723ec56c8bbd178d2b665e58bd491f323e456c8bbd17892b665e58bd291ef23dc56c8bbd17852b665e58bd091cb236c4738a4711bb2b6c46e48db8bba2c1a466cb0511ca236c4668ad8960b17745824d938fea295426887eb0d9e1f4c50a4cc18b1e18d42c34cbf998232fc6c98cbf06ee33026c9c7c911e50e161c288ec9b2323d42128906947f15c403f8a3e8da3160438886ed0da113062b884c10975362e2b8806700c536262b8809f00fe018a530c1f5023629845264a9780722a5a4fdc57313f5360e2b8808300c5299e2b88a3e9463299c47a4577824628c22bac827105215dc2ba42af854e0abc3c388f085ef23d417b89089b0323bc1178972921f15cc487493f8ae624fa4b0c32512c20c9a6bac0b50ae2020416e81a315d5039e47680530092039a491c32912460c8a202c169127205aa1ffc8f5080a255c1ff40e181c2))) (q (q (ReplayFast.packedGroup 6 0x1d944e284830aea13d467888ec8907152424183c702cd372647785090ae62cd44e28dbc9b271a4c6e48d93113533c63778cf09b9b221c6e088a311e623bc2848b39062e33d450786931a811f5e3eb83249b8323bc2848dbd8f5223c26c3c51f0a3a1492494c0dd1252037a04cc44d11de142404c46ef8dea248a0a8c7111ae21bac37789228133112c6de8097089a0f941f88dcd0ae6112c6de89c5012e113447783e507de0fa41f983f10232361c34988ed1b8202640a886bf1abd3706477869311da35346e481130b4e23bc40e86f512461bc44eb8d409b0f052c6c3888d1b81361e4778d8711e234dc50788f29b9b23bc2b989c51b9723c43d48d3716720c5a6e4c88d1a81283e0a583c704fe14a45078d409b8f05b40278a20923723cc18b891b0621371647785bf141536f604b844b07d20fcc1f883ef0296046408985a71b7a1d94445812b103a1bd46e1c92311d9370608985a71a9a36fe43788209b7b15cc6dd88f0932b208c4ca881c9b770a5c6d387170f620e144768db9810a0c9204bc44b012e23cc3ac8db7889a23bc6dacd3711e136ce04288ec9b631a3426785429b5f0f1c6d44d8d9b1a23ba6d6c6331152226a6d5c63d1186226a6d4c03b02cd369e3c387dd1b4b1c5c57b43b594462bda04bc3c7076a1134219843f07ca0fbc1f98096924307b449081e89b47046411d81d89b4314246cfc7cd0f65366e1ba8c5a9b331c2c5f74b4b8f622d2c6cd40978296366404b8d978232044a09bc18d0322219204bc8ef012e365c3458d9e812f026404b81db03b2043409b823f12d621946cf8191007205aa6cbc8ef0c66365c3488d409b3f23bc2e2867b10de2e8c6cec71d1b371c6c4eb4d998a1223ba6cbc099012e013c0b6810912d5090612081d88d7f093c35586be9b2b21f43c64d9391de223c4e285c30cf51afe04281e4876b0e9c22683e507de0fa41f98d930896113447783b50d7e1a4c0a58a0e8d7f23bc2b986bf17a936363558b34943b230444d4a0f847e046402746bf8c8a223c2848a0e876b11341f283ef07d20fcc6c683b50e3e0bfc181844d07ca0fbc1f483f31b2600e4225844d11de0aec02b804b00aa1afc34c869302d11afe5ea888f0d7e28742024d9399ea25aa50ec38511da28746c7c08501bd363617f8303058a0144138852919eb23bc2848d870c66045c0fa812103be044c2e98cf5047e357a6c3c8ef02960454089810d1a821a3434c81de9b0b0c4c18b806b1b0309f42914d7f80e20c4a6bccd79008e229c2944d7d986a23c46288c530e7e30845814d7b9186359a6bcc8ed01d201ec0714d7791ea06c44844d6d96622ccc0c58d5d832614a25dac085063d2ba616c827d176a2ba26adc167021e05a26acc8f511862b9a6abc1d9022207726a8c27f0589353e16c828b17393446019814d02cd33d612786ab03d9258e15d896305850c36479830d12ca0c3a631c411061d0d2659c838506921eea601c5ab0aa121ce47988730ef12f5647785091a812ca665f8c02964333ac65f8b2090e321c45944a9f91fa33ac65f884f17ce2a7c6884aff997e2bfa5d4c8fd17a92c065f38b0095b72f9c56d4b0597ce2c125bccbe71751239647e88e48bbb213c47e85dc948f23f45234ad991fa213c56c4a7791fa213c53b48f7909e2f9c47e88f691d7213c47e8be711d6318a559c84f11fa2aca471c8fd109e238a46cc8fd109e2362332c8fd109e1992531c8fd109e298c5bc4cf381962daa5acc0cb16b12f2e4388bca93ef21c44fb4bd390e22f4a5e4c87117912f064388bc0981733ac6054c0999d630225dbccbf176d2ee665f8cbd177114066758cf2885333ac67a43d38a021414292438188520f4c1c08259088a115a6a6c12b0225351e477824b1b01351629187551a870a2c18f404f82ce013c0b64d3d91de089449989b69a7705740af85229a73175c5ef4d3394062e3a698c84d10a22402697c551178a1b9c40f46d58dda1b524d4c77913521dea696c75f0ec21492695cc4713fa3122672c7c719c9349e12786ab033a240a1a0c339068223fa462c8f50c7a23146b34d1f91ea10944ee48cd91e631c419a88cc9a3310b409681e69a2f2f144d84d0d91de0564684c2490449341e477824b0146358a67ec8ef0466053c4db46e18fba1ef2185c6e1061601d43bb4cfb8f861eca5f8c5e1179e278c67b4ad58e061c242924ad390a62122065c8fd17e2032c52bccc7163d032e52b80ca91fb2b4c08e8ad4909f213c01e88fc99ef35fc3fd4cf19116206a676c289065e248a674c36b06c102ce05980b10f65339e017802a99cb133c3bb4873930628023eac8bf10e50886477815904a208821bbc3770faa23ca671c03300550b5616a82ba919b31e46468c9e8ccb199430088cc99c301bc5b94cd3985230f2663cb31030a2cca661cc95068a325a24ec59b104212743054cb199fe343a657c8ed010a0372656cb5b16c528b607288a7121911c664a8a2d192d11b6238846d0ef521ce4398d688dab1b546b841af835a06bc2914ca980f202724d7c8f10b6626bc3984ca79662187459944638b4a21bc5ec84630c1532762c3852497d3323c6514be797ce0a045f44c9991de0944649c1590439274e12589d2992321bc5ec4c8b90ea35a2644c24b11d9321e5b18b769907130c6b0494391de08744a18d6288fb11f45844c8191ea) (ReplayFast.packedGroup 6 0x9fc6704eab881a1152754c59f1981377e43b8dde9d4f0ca4044831e9d4b0d9c16b83609d4708b472e42df85ae0b7c3d44ea191ea1d644bb4e9f91ea1d946b34cad83560bd40408d8a971f2e3c5c8865d1959394659c836f06ea1ecc7284e1b8e2e386a74ecc470e96312274dca0317193a6620784549d2f1c5c74ac4970bcd3a4e248874b0e593a465178d209d1f228c50e4e8d892218543034e8b96721f0c62d4e8985320a5c28f8da689eb13d44794e4f80da0322086c24b03d604340f2491d93ae287227ac4f5123937de0368df68f2f23cc3cb8e4e9d0f092c0f24e8583f207cc47f4e838bae23bc740c22d172939fe0fa8125124139f631a86370a4939ee2d185869cf31c543c24e7791ea394c6b34c0b976607d45634baf810a0dfc18f4b81970223d25d6cbaf047e2eb2523cc0b148e317e4a68b26948f291c59f494d96622ccc4a68b1e98bb317c62e8e7585be1d744794e738a0a30da6a5c22d017a053c6a54e718826228c189446b88d611d429243df88260f7c49a4e6f83320e446a64e6d91de17444c5470f80e608ec0ec81d7929e075a23ec70f08f926ae386886f10a6212a0c1c80b1356203a0bfc18302fe23fa735c5290af601c4734c08b011e016404e499b9092266c41f4e6791da0dfc0234e65961a38e459d8b3d198e2c7c55049cb91de02c4119895591de25544e5477b91e61f243bd4a41948629026f5c2db1bd629044794e63918618b4452889a93a7274c477418b8236062c0b64e61817e397e4e287b09cbb065c60e479d993e32843ce8c851621396e43b89d09cb3169472bc86f1035395601e8b089ca70b7c728c75911e5393e36e88729c9b34b46f74e4b9a422f225c0c759170139264798315123e0c5a723c41708a9391643789d0972b23bc4ff892f04492e0645189a692b72e045ca8b83170a2dec4ad4e438f861d643de4d05845e13c60d2822889db13c427649a791ea35944d3889896532ca42144bb9977210a256dcbb9181123e647c8ada9817291c5a044298852302a64dc4291a0930ce57f8b07993632d2582cb0517ce2c1c6194c2f960a30ba616cb0518592bfe57f8500976f32e45db40bf817e23b2720c9b111e138661ec8e189c7f0a6c14b871d1bc132a60108ca8920710b403e8903012a0c8a6d6c7591b5937761768ddc8dab1c0c36a4c758ba231d271ec76b16992d3e1568b4e9a9f0a941c78d4e9c771d14566874b180526a64d488f2933326644774b9f8eae2e7a141c281050538e65d48ab486570b641954e3791da01e4071469b8b6e15d434d85469c6b169c2d2824b03dd38ce38e871b0a4938c6460889881cb23b4072892f01bd38be1c783910a4538b63198d649c571424714c6ab0c7a31ca713c91104ed389646089349c4732dc5db4e21947a23c270fc3cd08a938762928a8f0b3e18a42c74e1b892e2b3a70ccbc50b26202a2c7c58f0b0d385e124812703dd385647a844f0801384e436878c9c2311ec5844e0f816a02e42914e0d96523022705cc211851382647786ab0e3a17444194e07859e37c447f4e0591b2238c5048a569c071f1c3db405980b201840ee4e018e221c5c6fc4dff90da2e8a6fecc9f1bf714046598afe906737e455d409190663472047c08f012a0772045c08b012207726fcc63b0c7214926fbc021003e00642bd8ca881ef2ac455780f711d922be45788d69beb23bc11f89a59abe269433d4df38e2a1eea6f8cc4705a631226f7c6d91ae10b3e62482cf188d2c865898b209bd71d746f54ded81aa37ae16d88f29bd323bc6af867b049e26940f54a138e1e284a6b9c8f507fa25a46b94de78bb220fa6f2c16f122e05b24c5c8ef1576262c340450d8a1a29c4270c6651535130e28184c30c5613826f1c149029a148a6f0c86f1bbf2a3c41f4ddd85b623cc3ae8d369b3f2ddc5c649c78a1a367a4c6c787131a271a3ddc7bb131a1ec2672c8a919c9376e67288f29bb322944084dd78e3635c2654c90d195115ee0fa857a9bab0b8c6e9c411080d37462cd887d0c0a26743044dcf8ec61d9c29244e18ece13846b04dcd978a20826e5c8c11461372612581f9083a02140f54cfb8eb233ea6ddc4970b76369623f8b089a070e140234be18eb229063e387b2941f10b452047d7823205c234ac23302d11a466d287b08ccf0b044af82be831b06340c888fe89c702041504483813e028429140978232025a17dc26d180e14a20f1cb390f6d02662148d02812f113447785090906026404b844d08960fc41f283ef07d20fcc17d888d111e138c1dc81e289c708ec67a42fb91de35043488241047e01cc03a88f30eb233d44cc86870d2a1ac441388290b6e2f8417d84e31465078e47785b90c66246432285730226078c41388290cce357c35186b10fae0e141928da711e11f5e3db8be1141d199e319866704821a1c34a807311e61f5c5f08d9390f635a23ebc3850fad1a46345869119eb052c6d7485b8d1e216c46b4cf184fe14a2507cb3911e601cc189448387de0f94225809907e20fcc1f4844d11de025c241888f0a12372c1f883f307d20fbc225844d012e0f9404c8483111e23bc284857311e21b6c6dd89d68d33257c18944f589961542241c8ef0a1215cc6e6848316721f1c18b88f319ea364c507448397aa046447785090296044c2d385730d1a1a6434b869303b201d46e4812b1b82)) (q (ReplayFast.packedGroup 6 0x12261278aba88fb122423e4f4f96062c3a7a6c0a311d93d2e386884a9e931ac46b44f47984e2b1a19cc0790a5103d603d80f5067202727a2c2ed06de307a7a1c59f0b0d3d061768908848723bc6a68bf48457090c1158224917322e44804f3f8d561a126f5c2ed1bd53cf65078e0e9e77067c0d8867a9e73265c6e84f3788ce151a79ace671e67229c2be4f318b9a167c2c74f2f8f8e150a796ca3d16992f8e1288be285730ae42024f2b892e2c225a6c6d916992fc65e48bf09e5323bc0cb8d0c9e4f330c294833f992a0cfc64b4f2590a61c1c4254e8f8ea23a3a77dc74d1df537461ee84310b39048651387bc822b048408a47978db21bb46b8461d8c3a374227ac79709e93c8e217842514613c863218645147a275c3768e4c9e3f187431085509cdf04647374b858db221ca5c1c23f0d263bca100cb8304022e12708c48b16163844292459d978a208c4d886e70b3a154278ec2ed12a13c6e2ce89b0807f00b401f4c378e1a175461b4ddb8db2376a78cc7450aa13c5e19a8c6e9e2b125c72a4e919a16343c7484bcf979e278a789c23f045a19ea763cb471d8e381257fcc5d168e3b1c57f4a9f98ba2d1c7638bad153d2c3e62e8b0e97f731745fd49ef98ba27ba788cec70bb93c3e7638ad9968e2b62786cec714ef2d1c53b4f0b98ba2d1c76388f7975a23da784cec715653c1e76388e3968e238a782cec711b133ce763866494132d1c5044b6d968e3b1c5314b57968e33ca065cb47019628465ab8b6c8bc328442f049e39422278a633cc5d18cd2d4e5a38b5296a32d1c5a84c6998ba31a2781c5d110a61c1c4f54f019616212a77dc7151df53bfe3798822807f00fc0154efd833e06c46a04ead8f8e14243d94e3780663ab2079c24701e638da77dc7c70a121b8277cc5090d093bde1b78c5a9deb2d1c62e8ec711d730d44754bf194222f4c5f84ef382363794778c13303bd3bbe08e880a9ddb0b6c73b4da9879e21546d44e59914601cc4794e2d91ea1d645ae4d338e2a1ed2579caf311f12e462d38602969323d44528e2c822b0454089420396fa2e42100c203040214a2467c421119e39625a3cb47033e2d225bdcb6f16f634ca4d7c29911e2125c4d74ee591de3b944764eeb81fa037a774c0991a253b9e38887170a493b9635f8e811abd308e0a98c229dc7013c770ca61124d3b7e57e8b0080c7020c16e80629b77141c38b8dba9dbb125c39849278af614a403881e086530c9c4938328863325ac16d83189db723bc12580bd12853b66125814f0466028c22682289daf092c0518cfc99ef142467b4e218a4a373c6b849af9c4226ba76ac42517f13b4e719883e83df15ec0f744e189c23b1e5378a71017d3a1e5b28b771d3527c621289f09d0302147434e65985a30fa6c9c6b11b2538ee21282db082226044b789de9a9b18bc318852499ef1a4c6af4c838bb2161a5e6c8ef045a23bc0d28bcc81f703ec1c5c2cd0715300e02680550581012e025802705811e7e19f879f180530de24b8c36976b10b45da4c378a0e30da5fac8ef0d1a35025accc47159a31225aac9c715df02f4476499b91f22e345d048e5988e38ec6244651807205a4286c0530092037a1a6c0bf16720d343d443f987f20fc44ff42d985b2148a104c8ef034a113c5ca412b825623b20d3c12103d104ae43b899b161a2394523812b1bbe1dc441f85d50bae305c5cc88ef133e0f3c5088c5d190a34a412580851d9602fc28680bd0f621ea47328cab070a2ce43e68b550f8e30845ac88f318e20cd410486370c82069c5ad8b6f168e08b45018b6716f62d441128a6116fe34cc5b186c9174a2ddc5bc88fb171a30b45d088f9185231045778bab18d22fd463e8bfd191e328c7118bb91d8e25ac5748e0f0232283c6a68d0b1aa628bc6068bcb0bc233dc4f18bcf0c9f2f046918d1319f20262104c877010a23cc47780bd0f620e145f2896504960f3c3278be511de02f43d88385010a092c64188a51aca226c0d882db0ca207ac192810d052a0cb44b5803904123a02327c22d032e2ec4112864f032e08b453082db086e110c45383251da239aa327cd651ace1ff476986f5010a092c327881f0516383c3288a0e9da7358403a81d9061a046409d8e0e9d97305c477824b10ee20fc2eb88069d8f00e4202804900a6039269cc5a7103d25ce04d81e48413082421b8443031a05a24b2c31f12ca0c82403c8ef045a25ca095c99f182e21dc4cd829f069e34e44768ec711de092c1e7876f0b020a6c1a7822d032e26dc11280bf1cc2383c3c387a9070a04643e3804f02da02144798d4d100e04ac21681f1026615ec4b58ed2900f1dbc43b8ecb0da21bb440385a70ffe207a403c1e5085e201c44c4ed385120c826a6c42507e20fbc18f88a71a9a1bd4761857c9da300e4767c13708093b364b58ced064a01ec2944ecb8dda3b0a764c5a510493b1e4768c1711de0a7c1a78d39045a3b16477824b19cb065c69e4cb599ca23ca57fcbad15fe2a1e47e8be7109e2a1c65a48f9975a23e2580cbad160123ee5d688fa97272eb45c946c9975a1b22475cbad11d53b0e4618e589d8323cc294896b04fe0c5275fc1ad141d300e60185289d7b0b6475dc28704ed3ae643b8a8f10953ade1ba88f29d6b21b44244eb3864a0c8c1c28eb18dea35aa757c109018e05b2756c0bb008a00aa670c3170626) (ReplayFast.packedGroup 6 0x400e2e4884aa0030c941c285e69de323d42268c809a0f23bc11781971a0d22be08d8ef102e11f163e288ae9e1b13845d48b2716762a845048e4d16b63c34579ca0315e53ffe21189809ffb275c5f24ffb8eba1d647f24ff98eb236aa7fbc9ef17f93fd60ce8c589fe7112c3a68d369fe3067420d81f903d5192612d8456899b133432441d7847e075a7f7c8f50c663a824bbc8f50c6625da734c57b1cd214a2120c69307a619ea0ebc1d70481372e47a87511b951e1677387849fdb048c0f840918122346a7f5ce330f7939a60368e689fd31c546ff4fe784de15ea7f2c19d084a26026cfcb631b3e23e27f1c44d014605641288d049fc3214c7804b8d8d1a142433d428d82ea0a3247dcb8d11f53f7e1e788489fbb208c4cb881e9fb730947de4fd9893626d27ebcb0b1f1d3f5647a863d1fa7230c49a4c5598aa2fea7e8c70715a53f3e39f8c209f9b11347e5c75911e93f2611d8dae9f8f1ebc55d4fc58dea207a7e1c2a71e893f0635587fb8ba23efa032c0650a4517862f087fa9f7f1a3477c4fb985da3ee26eac19d1ba903fe07f8ab09f7b125c7394fbb8dea1bcc5d74fb986fe36e25dbcc9f176d3ede477824919c93ed62358bb6939723bc0a789ca9b1330bc61f41b7836e36227d9c399146e24142714fb1984a32727d7c14b1b2d36666cc85249b57228c6d54e6f829639ba7d6cf49103d3eae2088f7b85b627626dcc4251b7124be477814f179a24bc7ce4e89834a3e2a0dac425036a3dea48ece8912393e5e6128525092e1aac5ec4f919ab614a277bc2a71ded3bfe1168f9697db230477f4bd797ae2fb23c5c5a50f15072e0e581669e733ce47c84fa991de18cc624c68d17a9311e12a808506fe3cca165cc2118a2314c6238c4905962c0a7cbce0f1a913e2e16d861692db25b41fe4f8599e62a827adcc5516a13d5e208807303b93cc60a18f9c97c7050c5f14f2d85b621941924ce193923382754c51d1b0e3094754478b91961e2a726cb5b16c62adc74d4e11847607546d74ce1973e361a66eccdf19b9063e598818f166531fe7868a031dbd0b3674282cd1f0901e601080790af931f62ec8f2d1615276e4ed8b308a0b141414b8e1098d323cc1ba8ce097270a6c1a78e4c82030a5c0804b0597262c12364c6c916092de65c98b7897d71b245bc45e18bc22faa5ebc5e117ad2fee6348bfa974f31a463f4b5198d231f2523ca4716a523ee5d388fa967b2cf45a8491d8eca247270dce1b11e13b667c588ee96ab1c145aa4c6b8bb631aa3cfc79f11dd1ae635c8f56969b3d6c47a49f393e623d23a7c74f16993af60d88ed8935f0a5c4d74e3b9c7623d24f8c9f111e93a4e74988f09d2f3a5c4784d4b88a2352a70cc4271c31382638d8e089953007c6544ae995d223ca1b6c3cd06d932b63148f3093f7027c65648cd84f63af23cec6390b4627ea235c79d11991186230846a9d0f3e5c5804c6b892e1aac648448981ba31ac2444e378ba23a1a51fc2a91c6d0b560358a3e80ef00e416a406580ee0192751c1431d4505060a281410a453e9e21281ea9c6f051471b4fa580e202727a4c6970d1216da15cc1191bc90ade15b82b8918f231c7a44e878d56189c55d4c03971a2bca079c0f311d9197632e8e868097012c60180e09f0b3e142bd4fa393ae3a3a7d0c8530dbe2022672c8ef045a33927cfca61082239aa281c5030a0e14926f9c7dd1be53e76477822d034a0892660c5a119813e6e5048ab69f331f7474b4f979e1e2bf65018afc98cf23bc22781b11db5314e6298c669e7f1aac4c54e1d8ba23cfa32ec65d171903f655880fd155d351e38e871b1c39040614e8d4681ff2abc07f81008cbb19745b74f379e6e2c02494c92911d93d467a888ec9f2b20ac37388229f270dfc6dc4929810a09544944f9188b20f742188d2e9f1f1c5441f4d139936344a165c74505962c045d08f379ede2bf22c7c6290b1d3c666538d2a9d3b311c6248e9d1e31150e79b85429f1b1bd44b24d7d9afa319a793c24b100d3c7647a84211e392eee2d58528974b2e9447d433b86762eec793479f8c4e1a346b74435868a1e7a1b6c43506da3a627c5c6ab1bf2262a6a1c4210a4624146a14b3b96762d427c4c3cf108d102e20584069f0f092c4b84f8185ea3e024f9c41113e5276e4ed8b3298a33144633469580761a5226ac4d509813e161638e849f0706a40d585229a8f140c520434391de028c6a3433b992a325c7938343067606327c0c081063d3c5e3838f169eff253c0f34f7d83323dee0938bf89ef318f44c5493999be138a0dec1bd039210020edc1db127207727bbc1191ec53dd65048b649ee7229c18f828d8dea0a327b8cc59114e15ea7b7ca0915ad291664a8c9719861e7a4f1ca4513c51e7e3d1879e95a32a3c5684b91972207a27b6cdfb1ed730a464f8c3d191a3da66288c6718f13d9e3d187809ecb00cc2024f63845a050c6f24ba196622ccc6b685a91e3d23e65d088f880cb01941504f618106360c45380650a513d7e042810c8203040447f4f5d8e2a04aa7adc4190816100274cc23d1d313d664288d310b6e22ec4104f579192322a7aac8f51e4238b25f1c22d034a2f8a78bc86d15a50826477822d041131ee12786ab0d7e253c04281e68f3b31ec646879d1e2e327a2c7c5a30b1d2d3e02280a1169d3d4e176836f01620d827a8c0851251)))) (q (q (ReplayFast.packedGroup 6 0x37ec4774b6d9e0e2db21f8cf0707e13cfe79f88ee848309044774f53889e3d4a282c29b0a0936d66da88f29fbf2304803400d835600327e0cfe511e92e365c688ee9f7b173c7de4f8b878e3f7a744ce8911e9231e7c588f48c4f189c7e0487b90f6231a71bce3711dd3e261e38f88938723d449a89c31ac936f66de88ee836f0ba40db4f0d80de3c32814c9a511dd1b563af86d49baf1dbc6eb502780e21a62718ce3111e94096011801f1ad9408e2168320a04329b40f748458b7a21125b0c03b16c1407e479827f065e3922792c86d1e493ff64e28ffca03323cc1978e4904be0c9a6bfc2a71afd404e4b583289aff1c7c6bf8e6791de23c460b4d7f91e20a8c154835d06be1c7c60b82ab0bae37ec47644d791da021473344bd897a135a4b9cd7f11e5031606289729d771c54478427984f23aea7f6c8ef0c662fd2402c5a1203220144104bf19a42354c5f849cb91de11444e5413f83ea05f409f4fdb8b4e37327e9c633114a24d27bcc8f304fe3544138c2711c913b460f78ecf859235426bfc27d061d11567bc88ee887310e422a434791e610541a38d7e9bf7092c0d7821c9b8b0f1c3334089812a02240f84dbd9abe268455d4db580e20ccc1894d27833e18cc5264c99878e1a52462c8f50eca231244ac633114a22520dcc8ef0372383c64c4cf19ca61d6472441b780d206da654c07103b524fe2c6893e971f104c20889349707065c1168a6096470e1457cc37f0f69288647680bd06fe0bb41258baf1f720214023826513f3043429449e590a6267a2e9c14f0ba623ba4e6c1a50822355a457c86f13f121c637a86f30645138e47a862d1fa503be47680ef06f6038a239c87d10350fce591887087e32db447c43e9870a0c2e3ee832485a31f744e642cd994237ea15ac1f51fd9054670c8550827b013401380de812f32a41f883e507e61134477844b086610fc1e385090772054438f8be111e60b340ed8699012e2e3c197869317063b44294409788961134477850902a21c7c5f088f3055e23c415683b911da0f1c654813d07e20f941f483f3086610fc0ed8699171e025c29184e31a82223c1a687bb061a0e1414082b51f021bd419788ef0a1235046b889d70af636ec76742cd80d601c404b891082a31134477844b1b6a0b341f282d102a21134477844b0a120fc41878b391b7a23bc284876f0ee2223c81042cd87e60f9465482d107721134477844b078e0fc4219843f0d262e0c16688f30d323b444b542d1889a23bc22582d111e636d2168c15107721134477844b0a1223b423983c7027a0fc41f483f3086610fc0358071012e148c0198667057a2ce417f82d104c623c449187650f510b46019807111de14241e389e50592248416884050d2616e4181c0851bd10b4602b8a2082a30ee44768473078e32a409e83f107ca0fa41f98433087e113414082d1061623cc035895f00e20c0c04b852300660afc0a883c7006601c447785090c7a38a43558405186222bc17d41518592248457c856f11de14243498d3f1a8227144eb815111e12be6202810905f50b4665483e507e610cc21f81db05920fcc1f28ca903b61134477844b07e20b4401c857b04de1a646da49e591de18f428488f10f521dbc3b88f3e86171d6445187c706150b260fa82c885a311cc1e3866711e6404a166c8ef1b690b260fb82cd05920b44294488b80e22e3c0ed4887967223cc4b58699062e2be467844738e1a1134477844b1b4223c4476844b0eca1d644798ca9027a0fc41f283e907e61134477843f13ca0e1403d809708e61dc44778509111e1dbc6e287650eb223cc79f8bd5184a3f6c11f898b010a36e412786bf1a4e3fc419685a703e6327451a811d203d11ce478844b089a23bc4f287d90fc61dc43b788871116408c0c189b108e63f6c4e250238ee211344778509111e1dbc7a49021961619ea80fc1d900d6308c291803302cd4076096825503e1406e757896a9cc714944e286d09c4f1d6469b408d811a2e3a634cb8718d132d647987591969370e4e28e62995311347d44a2d945a23b209ec44d1f5204f250ec8a5143907fe65481fd03fe23fa50ec765143904f680988f304fa23c422688ef0896404c479850907e20fa44b7813d1c4e1ea43b2832f050e370a09ec44d0896404c479858107d20fcc80f813d20362ce43e683c7057a014401e88ef0a124074322864313ae3b9c24b8c4ea0371bd447785090b021ea43b8888b111e0a2c80d8db2a03f0fc44b782a504ed389e00b8015167239241328e26a03b350411f8f9ea03723bc43e8c251036262c12790168f2b1a8c3588794a03316847d85013889a23bc2258db58eb236d27ffc23b0af639a408d8918863309fc18c4ffb9ffe23d27a1c7591ff623d21ffc8f508422dd41ff409390de211a02ec09300ba0c92314c6291e851a66479869906212e3e47980950d32404a5becb6316f62df45c750178b4e16940f2407b803e006403d896b06491e2e43e878aa02b133c3e38546a027025404683109e1b0ccc03d80e901392db62708ba9164e2cec5b28b6d0cba3c32808c28b17693cfe6128f3ea01f23d43ac8d6489af135c6b04b3791e61d6c59b4bef8dda2fba806c8f5138a3592006c00d05ce402e03582a0a013048c5fc4d7b91ea18f46bd5007885e0214453500585ae299a74fc8f511823a7a48dc96b1235) (q (ReplayFast.packedGroup 6 0x24fc05f860b0c8a190c4938ae38c6619dc3398219042a084410588f108ca23cc3488af7111e36ec24b8e2f15c62984306819312d524fe47886ed1dce2bdc3da84971672313c57483c720c60464707460ba0f6249c04280b5017202fc23288f301261bd410d8219042a0844105818d085e04340f5896507060dec478839f017e177e72987150f610e7e4ac892312d6119447981f314ca182c7428c910bbe31cc49f8dbb0d4627143db87cf073d0636042846511e61bd47768959031a119447980850dea3bb44ac8e1f07060c6c478810d03d625ac19681f314ca182c648893f1b7627147778d669c3f119447980850dea25942128fd3085611944798a61078e25ac30581371c5e24fc8158dbb11e106363778327085a0f7c212842b18162f941bd8fd309521dc44788c2510fa20148158ee71b761ed47798b391e2a221c70f818d0b8d324609b8e2e924f23c405f809308c7086410a820b0dda16944618e29078e1aac31e846511e6174469987150c4e118c3d88b83124e2e3c64886ed092e1c9451187b10f6a4164729804f110d118e248887d0b4a38a4355863d0ba2401c699871508c6183c29e8a230c42418482c8f629ddf28dc7d54ec985ae404a571cec3170e38bc4b588c315c62e0a761c1810072171a730c71d2019391e585903a9c5f0f1c2e38dd7007225aa70ec27d18b515363e384cf0a99380e208907920ee221a6ebd07d1d5e2eca6cbc4131cb20c3a467c29f1ff9182e1b98e4688cb1d64701409388ca086c10a80bf012623d447680bd017202d451b8b750c16169c43790311d1223cc35cc0d51d75182e47a8cf111ea21bc71f90670e36233c2d286b90c163f7470e8df919061a247448c6111e635de52187b699e310947404bdd90de3b22457cbc51fb919a643687151091182e437903510023f72257c70d1fc10e7e3e089e087370dcc7424093842a084404985a70b4a1684476886f0ba23a045ee842f132a0e6c43787ff1bae12ba1cdc84b0e361c747fe409395de21bc2e88465042a084447680b9016a021430586690ba20e6c1cf8b751c5e3a0404987fd1fa919a6761881b085e0314707858111e23a5c38a89eb13ae3984400890e8c17207c412839b073e230c740446590de119475d8ba288cb23b46bb8cf110de086410a8465085e22bc40d85a71b2e383c2c084af9d2e3ff2232c4651aee021405e8f4d19e221bc10a8211017e405c40d881f117a12bc4448b4a895f17444378219017e082c30590730aea17444378f890cd21a8c63087b70f6a151425787710e3a00f482c81668c17182c77c84a118c21ed475d4d77843602fc47a8d7705da0b6c4798dd39cea380a6b5c4211ba533c62e8821b042a02fc478887711da02f405c80b50e2a3e3c74b80d50f6223cc73a8d4f0a4615cc73089e993d223d2605c42f084a24d2232caef11e2086c05f871501aa1ec484388f10e2a288c05f87b10ede2c2c73a80d50f6a086410a821104163fa443685e71ad63e24232892711e221b47f48f89167223cc31988a520f2407c5de888708222e3c7ea8c0a924f2ce473a88f320f2407c5de888712d614a42098cf10b520a045e28eef124d421e73a8c8111e542167a088f4a10700e40c08168a0fb0444099816ca0f72bbc10a821b20f641f43b282f69347268c47a5081882e387a70ecdf91c3930660938c18a0f741ec47a88ed017a41fe3b2907ca0f723b483f87630ece2c2c83d80b9146e41ac478507f95de41f66f988f0a0f702d447650798046007c08d8b731ec5293e1e78855149d023e585906a811b23cc0478071011a027283bc3cf10aa2ef283ac8f300e610444b9507390a21a5c3e788a111ad41c638a8c16932720444c9880c93831ed44e087b2a0df373c6f94f0f9e1e2bca2c7c5d90b1d41b60bf8de4a07728f481d4b55938a2d521efc42f07bd41ae38a903aa0d323cc4b58698a0cf1744775c86f107d010e47680431dd536864e28da0938f1c344e35065944e1f043da4c0b885e302a831c47f007a059a830c71d1611417e77387dd0bcd2b562928ad51f79282e47785c5141531a6634816882fb0f1c0be84049a8b10b46a2505d80663f9417d8168a0b71c4416848338d5620ca497c8ef089a24ba4f4c42113d1416608e8fb099c7054c1568ce2a0af0e8468550558eca268a168c2d111e1414e29286eb1c4141460cf86331259413e144904d865e0c8a4e6c07313993aa6754876f1691412e21082db19d9412616d8d64a08f0acc01f4fdf82fe05b260ac383182927e61e883d711fd0f6e13183da80f710bc4618fdf00f627e2822c08503dd410e1e3803b04d927ae38a89eaa08323bc6f18bdaa07f0f3c425448b89162c2281ec86d17d9078e1b381e29d2b1c5c37987dd10da3a5281dc86d107d40e647982d71b693dfe7bf81e49347230471889a31acd40de44e89349f4b01f47d24c0b958e3abc6054d0791de341c4a483428e9f1c4c3a7496d91ea25b420050358ba2024a819c5bd0125037e4768425010a095445380df00bb01742945031885e108440d44f1845a13c278ec8f5071a112c78e4c9d869e0a7408e8c9ca05f1bd43798328a05b00f42a5502b884a2f944e288f4a00f18f470e4f999f3223c23bdc77b05020af27f2c0331ab5037624d8c8901b93a961bf8ea4900b0a644024f6183363d82772d0291dc93bfe0cb8efe9e0f) (ReplayFast.packedGroup 6 0x42c45cf86db018e0d345cd8523004a0e9415e40c7869e0a6c04b83990b020ebc4e288f10dda358c1f583f5173e23cc7cc90b10db6021438883f707ce031c5cf88f3069e0a6c4e287110b022ce409a808105420bfc1a48324826b34d44778d3b13a5031e18b832f065a0cc41d18509076a0e147b982910262031c6788f5f025d031e09a83c30b4e031c0848a9505ba093c12c8247111a29946a08999157608fc2e9816c8787006c2bd8920826b0e14042896b025e01446818921077e0f0c12c81351e590e8e1c683ef07d60fdc4778d631ebe274c4b583a300a101fe03f8d3a9a6b0d3c14d89c51a690ebe15683af073216041f78edd11e22e7c1cc8911054e0d3c14d89c50db614243d48b3917353b764778e0f1e0d358e46190aa85bb1bb423942d985ba0b6268ec109018e05aa07bd0271ede03dc4ed494991de26dc4a48d6284a710ac1294d1b91e221f476e4339867207ba5dec147078e2ef241acd1b106a3472851c3c72145433e4778e290c723cfa74ece9d11e143365768bfaa1971384864cf63161932a60fb8ca8a18f2d44576404791da021402350c58e3a3952861c14f045a08a2805c08305ba402a120c29d053e191412050c191e6290c5194d19810a31b44a78d1889c3138459d8b3d129a40c285fc42f0846208a850c8c321413e6e7cd88f8a117273c718500591da09546c74fb782863eda64ccc99021e36ba7cccd7f0b020cf61b39004866f00cc2028b73066e0cf40bf4d8d9f32422a0c2c1851b1927ce47a842113e542f61739028a13f41545bd5029884606748544e018706427a2f2ca431a6d06163558d870c7637e47008c25092e40a4627860f007a17941e3818508091d9e3ee87670f61422e2b78e97070a350a7c2cb6f14062ddc47d43b591e214241da4cf399e62cec59e894d1f0942265ab90909e23032c82a86c992b62dec3644e0385b6380a62bc83f077236a4425407b918201ea402c34f100930be85d8f1096a3315c5a84ba798ae2e9a5fdcc5717f52eae6178baa988330bc6204c2d985a2eaa523ca4716cd41565238b688197291c0654ec79d8e2ada813cec715ad38e67638b6489c3138471c4ba989c22ea2679ccf31c71019666f80649e1f409c4794b6d96da3c3a754cea911e91da63b488f4a0a710943c84f978c7618e47cb4c9d85323272419cee720a5115641988ee84b7174422a41558706096a089c1550225089e11388ee9fa7007c844479f8f3e23ba4f1c2d713c5365e7e988f4982b228c6cb425384a6305242dc8b110b5411e82a88f48a0b0a6428242d5816e0b52245c0b9055a057c01f42ef85de122a60cd08b11e908d61b982348333066460c4bef8176411a381c70317dd3ef63848fbc8dc31c143704fc388963f0a848c95b2121424e11990928d932e943645091a1221b2285dccf3175103a6074806f019142e648680c89a8b38cc425450d9cde351209ec13d0a1a0592205c41908150b5617282d4801b004c00650b78b42365222ac6ab08a93a362d0825c943321f47468a190aa1426603984111b4706a46d14713823614a4486909888831c4c60b425b84b6107c2208456977f03dc07e8bbf15e142d61eb84569c5321f47cb49e386d638a21f9c3f313c542ce20886d98db223ca4bbc09712ed0bde47982d7203d047e3ac82f6822f0a0436f8ef68227045c08f83990225246e47982db12353e4613f83c71f213e960fb83331f4942c6382876f17dd01963aa8064a15f394c47a50ad817e142410e50ab8b4a11ca330c017001e004c47a8a370cc142a620890a7a116025c1c68406a13b42744794eb79d6e25ca325c19f049e192c5634895845a171a04ac8f50822025221cc8c111290da620b823d06d210e2851c2a708960ef249cc38d089a428a245c015002624e223dc47b0915429611d8a4c9b6314246d850a3834a0d02850c6411acd35ae05a82d48af32ac455780f70af22392071c8ed06fe038a1a0c2db1ad506560ca8340a13f096422b509d86ea41d284dc0eb213300d406442278286089a727c0e91c9d425e01d83c706de0a9c136509589060322849c14f12a93d8e58f86191ec542465be8ba49f9b11447e68d36a11f1424797508d9afe3d123b4c74d0ed223cc208908b880225bc4c0408f85360a5c04741df823641f40ef508980320084735502792d6409c2944f599eb2212a030c07d00c207aa843c42f07d6226282cc6890d2e2402826c5d110de212a7a5c5cd1e953aae2e889aa9c431bc47104c3f91e21bcc43e8e96846b08d421b83cd1d552e6e47982e917352eae5d58c35187d40c62708aa0a05709f46cd501386da41b23cfc5090f3d3a6e0c2860e91f33a6c47c4fdd8dea3f725ddc0f701fa2eec5784f63964e2cea7a0c25f209939de47a82e31c2938a66bf8c1e989b1aac6264b91914a302a1f6c42f07da39da5c4cc5917211e461768fba8f1f1e3c3c8872c8cc323d42258b891e81127e2c9849f0cc61984698880e9c3f21dc7c749e593821edc3b38e3287ff1c344f2409591ea0b6c1ff406180c20254192409381262bde83888f08127024c47a8af7072e0e6470788ec95ef024c10d8215210a024c10d8215017e2bdc648c8f30f8e0bdc3db4af7842a086c0498aef9ae6104447a409381262bba493c59b1b99024e83d80930c173d74478409391da02fc23280930432082c30586450c86))) (q (q (ReplayFast.packedGroup 6 0x84c0fa821315ee010c22682fc83eb3a042d38b4904ba07d2109c8ed010a2bdc021844d11ea22943198c0b042e08341e3821302b23fbc47981111692394c07888f110ee1c544cc445f808a338a17ec68b11ea18cc7548c4c84a70f5c12941f58ee23b9c28486330ee21dbc4e28c650bfe170c6d241b58f6628343b78c2482fb0b5c6bf8ce88087132457b804311e223b417e8633172206d417e8633114a2bdc0a3804311da251401d837508be38445de901f02f906d64798ff91c5a1d640da80970a1212945a7908d120a1ea459c86b900760f1c476808504aa0e1418f854d1af2048c0fa454d813e120c488813b0579129617e863311e638b44788b37094905f60be8f0e88bf2d3c7fc8e2d08be38b404b850913c6153217ec2fd09933fa44784091812220d4513445f836a06dc1ba89111c3a148a17ec043099223b447a81b515ee051c5a7890508be23d4482896f05f9132647a84c911e60b6c0218af7028e0f1c4e744c99c6e163c6c38b9f11e1117e7088d1e85fb38447e0415184aa346203bc5791d0d010e0218fa911e9010e47885090d1a189c02182db11e2189c6d98425139221f47d485090d1a2bdc5fa8efd0c623064773841313b201dc2ff85f71b7901de4c6899912d6161403b8ad50d361ce436b84c902a1010e47987c7202a36c45cf88f11b661094284868d1bba3bf412189d908be1c5c6af8ee511da093c0bc8b23008501de1e3898d13320bf4180807712d51a6e4e488f11dce36cc43e80f1131a27244788ee710fa142434687cd0ece25ec56a873b0e461c8437689930d36179a4ecd00911d91a6e3f1869a832732146008bfd191e0cd463783f482232e1c84181931bca25ac08881f083eb07d40f349cf939e23ca0bac1750a45273e20889ce93a723b4042837f19b915fe5588aaf01fa15fc52249cf8476216a3e5cc3511e236243e542f185da0bc45ae499991e221c4800498d8e661cc41c28f8c92d306bc63649459cea4122484d0651a6122e66158c3d1af9226e16b837f1d99216e479803b18d1210e011802116b1200e1c383d91d391fee21884591d39006e00c801b16b11f2e7ad8fcf07e91f1647a88c31b2d1d9e3e5885a8d1f1a3c42887c48dc30f541c686e08e4f21b425747038a3a1d9a370c14721451b664e287b28a9b3aec67d443991ea273c21c44a59e2e3c940128b0a88832dbc25240f18c4e17dc07842dd899e0eba078c54d0a1203c42ff868d0936110422d88ed04aa0b74476868d0a1223d436c8dbd017a35fc75242dd91e6133c16e8f2e8db3113c6af44418a9a23d428480f10bfe1a3424d86851b7a353412485810881153628485ff0d1a18cc2fb868481e31b6447886e111da1c9c1c285ff09364014078845b0a12153452046e18db223c428487c71a651b662fb86e10db218cc479819f1c751b862ff8fbe8db317fc36c86310ff51b662ff854d1c66419a2a6c62f0bb23efa279c4f3117113366288ba68093142402444a78e2a2632236c07508d90fd661483f4894b3dd417f446d807640b2021c04301bd1106476837f036a337c65743f59882431a1f7c38507d70dfc3dd43e7854e0d9c5b843c3810a10947fa43b590da379a078c7c70a121a340788db0875f00ec01e908e869b24441de4193a106406a095c19d1c7503960d8810c811323cc23684cc80f302246fb4057885e3d1a029c01900f1009e01c802680931d940634027804e1c541a6887700a601244768057004e21dc2eb8715077220fa02bc04f074e0f3c42185d101c9009e1a68053009223b407283af069a1c54095804f0bae014c02b8049004e0fac1da804f0bae006400e834d16e621dc38a80530326012401388ed0786125c30383e6876b0ed447943eb843202fc2eb88ed15760f9e1278d8e81cb23bc04280e4878702fc4eb8c170b02052c66f8be0876b21dc41f8f030776199a1d7c71510ee0ebc47a8161833a3774484412b804e23b40b083cf078e21dc42185d111de2e5405e81b111ea263409543af809a013c1d283a3879e267a026c5d7076620fa013c027009a0d360b78165128a03862eb8e1e809b012402980e0804f009c02680e086931d6444d432196de280c79b40f181e2153218bca031b3d0bfe5bb88f885bb23b41bf8f50856b22644018994855f227444c42a180e6318a12cc24f0d5607aa0cac3850fba36cc453418f96622ccc0c781951ad9091e1908969064d04d62928b0b1cf503e68188f6f1dbe30d44788f4f0af23bd2030c1b111da2884125837f00c1031e3e686e0804b23c45cf88f3004a025c2128dd507323e644764025804a025c478829b053e0d3c4e28e630e220a0407c88ef02b227d405f8703173e369c3d8834d070a031a07cc34f0536271428488f10e221ec41c28025053e369c3d48b391cc60a043818b9f018f23cc47682db1b720cb4198809704aa109485a80851f5606745cd82b5146e0ebc4b5804500a2401407c8a64804b23c414d829f069e009473190b3053e0d3c14d8e63018e0b6c36c40c7871a025c4ec4025826a0094063413591e20a6c14f834f1cc5031e25384a511e2025c3cb8fab11e501fe7a48d5e804b23b4478839907d60fdc04b8581004a365403f88f1088214241f78399055e14244788581053e0d3c5cf8da7067a23ca03fc8ef1c1e092c4e9807f202d009647883990b020a6c1a783af138a) (ReplayFast.packedGroup 6 0x2fbc019857b080a061c20288f30092371415e8293050203cc07ac7111c7903ce024856f11e608341bf82d713ae2f5411f905d00e20d1c07980f4830f226c1928189030e219207ac0f511fd2d7634985b905ba2f54127819f141e2b144e8ccdf09ad257647289d08e4b23b44788715058e092c0cb88f30e4a10dc3eac50911e623c41f387868e4b353c6ba8db3085a3afc73f852309162b1c4b58289209e408c72983ee858f085c21b85090c7a1aac7158c4518620f1c47988f1058e23b4478871511e210dc479893916ba10663e087d4858f358c3c5887d0b4a230c37a88ed1dda20845c783e7010a20bc5aa8097036b069411a81df036a35d42458eee836b25ac7878887048e248c13f901f000a0b1c0da838308320adc392895c836b1aac28487b5036a1ca461d4b559ac61bb4461887d0c7a35ec49a877108de38a23eac63d0d5614242e890070d122d543f187d496bb23cc21b8b5787ce23c449c863d0d5614240da87b50d0a1f8c3ec868916ab21dc4258bf7206e34c21f3c2d708a20f9a59bc197045a0b7c7de8b231a961b640da85a1193a009c03d896b152b40bc23949f38ba221f47468241147a2e8a4bbcc35184225145b18b77133630a461e88f1163e314416585791e1125b661a8c21185230f45018b6f11e22d6c165484594062dbc5ad8a8506423b7c07bcca7204e03dc2188af0886f23b44788a951a5223bc4bb88f5034a23cc2088c7117522d6c5238945173242245be8ba50e7627bc61a8b3711e22a5438a887711de25dc1cec8f5034a23cc20889f305b635d4210839316ea25b421b8e77108a15bc2218e1f133e08b46f180330b9a0f3c779816920de412c7878137073a248a59bcd0b145e2014116833505b62bfc22783ff1c3e38fc6558c210bae173477980591cca41bc5ac8c851eb62ff45f48e231772193e60684f10bc212943274aff91de2b2e47a81a5082227c254ac97713eb04ac479497792ee23b24e8c9db06423d3a4bbc9d111de23c45ad894516c62ea45238b7d17322e9463890890e7627bc0a48f5d08a232ac49788f3066a32145fe822d186a2c7c0b18b0d206225dc47889d102923d741db83ad02c61c5449783c711de053c4798d75045a0da447889d102923d744d3c8ef045a23cc6a789f486d3358c46185a50dea1bb44d883691ca61dc45ce8eb9151e1ff46ac856f092e0f6c5104369934e0da43fe85d513d525de5b78a03032e092c5bb894911f225dc4e987cb1842342c5f48c29145e388c61e8bb90596303463c8c8d1bfa289e6898d230a0e17842828bc91a42343c67c8cfe94432d7c29149f5832e092c7378e0f1291276658f89d9204a03e24eccc3511e22c7c7a78f1901f105264788149094d274e042824b1a9e3cf24e8c8f105c223bc7ae89cf829e08b40cb8b94829323bc228814885c323bc0cb8edb094d058e43b8715029b21544e8414990ee3f44477822d11e60d9c0cb82d51d8a175c0a681491bc621041558f8905c209f47bc82bd1596058c770497790ee214c61b897693273ef46d0498d8c8225ee3768d6292ef3d2c5aa42019f36266c78480fd040125165d490ca902721bc47a88a510a626ac7a585d5138a403431b8e7d1b321b5c47a8dd9114a204c44c494190aa400a482cd2310bf33fc687883581322fc2402c855206510de21b840d08011f166948bc084f709ec29447699a46343c72584eb0ed11e9e62a90cd0e7e382a3b4c4a517ad1d9e64688031ed1044666381108d3733fc34d473b986a23c45f98fcf18591cc67858ca115fd1c8e64f8c328e43326c60746b99936345204cc099181d1a6e04c8d148d17323c60045ff991e3292065c0cb16fd163e5ab8b7e8a9b032c4ad45079aa62f4a282cd53179d13c66aa8bca89d735545e944a59aaa2f3a24fc8551c0511be14e880487ef388429243db8a0e43121b4d0a111e9023684588f480b30164045808c85fb00444e942a1854223ca16eccf711dd090612088ee84d71d943b4412b825623d212ecfb711dd096e2158e008353066c80541138352044a10bc25b11dd084e0ba8ec6841b0f141b442078e3214120bac4e11c7104466178b3a81e3213442f8848808f417c47840438426011c47980f115ee010c0ac87591fde25dc1cc839707ee09240888a3b045e08a2088c2130c66011c47988a90eb236b445e85090d1a32d426787c7202a1b742a18a3308de13ac2a88593093e1e9a023c4c9008609741098633040e2bdc47688a51b2e2e444a28047070a024c7518af708be010c124808501e203141e38159041a085c0888923201605d212ec7c5040f084c02180f115ee0e5c1cc809702b2081a109c04315ee23d40ac80f112de0e5c1cc82079dfe23b20fac26b07b5079e478872d13721cc2078c0f11d762e8c3cc40f195ee010c0fa82130c662e440f38af7008605640fa821311e20f1c43688ed010a18cc5c88ebb0a1203c40d88deb13323a8c0428251017a082c5f0811111e5079e3e28d9716923fbc72988f3008e0e140498ea2808f0f1c476808504a2056419281e71d86082c02341e7810a09444b5807b0246081c83e81e6842723d40fa8ebb008614246f582131ae60b74105825c85bb010c47681f511ea2bdc128815909e1097657b83c70d1a010c77881d511e60b744a04213834a010a0facaf70086113447a88a50c66302c10b88ed11e2)) (q (ReplayFast.packedGroup 6 0xa044394437947a215472d441d91de322421b88f1083a3394070443791de10746a588ec883b01fc47888ef0eb21f1c18887a911da02fc1f9c14f058d08063e58f5b10860802188c4a71eb90b1e79388ee83c72a6c4768a8517d217fc6468c79117215fc63f40ff817e03de49980f388ca26e45f0407f91e210dc83889f5086e23c403f907081cf2a1407b8f6e80ff23b44798437058e03cc03f8335190a31c45ad8a85128a2d8c5d48a4716fa3e145018b6f16ee039c5cb899b0f962fa42a68b050e7627bc5fe8a2f1a1623c41888c2101fe32ac7118bb9181a2a6c4bb8c79191a37f468981a71642058c5888b0d03132c7c542903114062dbc5ad8188834f348c6858d011d222f244fb85e119f20fca07fc311078e23c416380f31b6623cc153836705aa0bdc16b80ff0b021dbc01286d10db61bb415a8e49057a014421780330af625ac53681a70a4503fe4788715086e23cc16380f300fe039c1888c2106ce0b5c1bf80ff066a32146388b5b150a25145b18ba9148e2df47c28a0316de2ddc5cb899b0f962fa458f89d717aa1a4c586903112da31e46468bb7153621144ec8b110e4608dc4ce86b10d120bdc478887d03c603cc5178d0b1a26348c4798437058e01fc19a8c8518e22d6c4a28b631752291c5be8f8514062dbc5bb80e7172e266c3e58be90a9a2c1439d89ef17fa2ee45ea8693047e23c42d08c9d004e3b840ce8cf910bd078e4e28ffd03c61ac443e850917ca1ef463d8fbb18c234e211bc9d71cd903fe47983111842083421b82c701e601fc1b382f705aa0a9c1e38335190a31c45ad8a85128a2d8c5d48a4716fa3e145018b6f16ee039c5cb899b0f962fa42a68b050e7627bc5fe88f11b6628bc43e8d0b0a1230d458f856f0b9e1c5c6dd8f151e562c346e282bd206233e413e896d15b6308c536852318f2101408c8c8d180e0a4c8318bb70af608fc11b8ee91bd2348c217841d084a10ac54d88351f2a381c07f8d0f17421cc467f4311886e098e78188f083c731ec7dd87d90b4e3eb2073c8ed058e065c478843701e601fc6d9850911e6092c6ba83e703c60f1c116814f1706098c729876f0ee23094188867301ce0e144dc846d11e615bc6dd8f150ca2059c4b58f3302320ca41ef8523050e3c3a236c9c50ae63a342d08c9d0ca234444b58ee10a460a1c19440e791e21c543b78771184a394c4798b83029e08b41e381971b6614243da8377203e11b404988f110fa142424b8dbb1e2a11ec74b85c70dce18740738ae488db271474685a1193a3b8a188c76f0ee2309472988f31706053c11683c711e20f9c0f1824b032e36cc284893b05720e144dc87d908da053c11683c711e635d412581971b6621f428484971b763c5439286030ca2059c4af8e3512d6071c0e4831088db27144eb8e8d0b421a143288f4900f6390215cc8f10e2a1dbc3b88c251ca623cc5c1822d078e065c28488f10f6a0ddc80f82b911e221f424b8dbb1e2a386c30685c70b52357215cc9c513ae3a342d08c9d0ee62a5c770426391e60f9c125819711e236cc43e85090f520ddc2fa838504c61f8c33986a317ca318480b8fc512c9098e47888f30a1236cc12583e70f520ddc2fa89b9070a1f043e7814f045a35d40cb887d12761c9413186450c8619dc4eb8e630b02009437682b5085e22d480b86030ee6279c06e861318c2383c30f82b884c70f1c4798bb117ca31cc80b81eb12ca194437a857b103e09fc1318f490aea0c3423689628e4b053c11683c70496065c43e85090b9e125c6dd8f150c0619440b38e350af60464488826c8beb0f1c0cb8093097b1ec4861871f0e2e1c4421d844713ae2f940f582c91aa20afc01c857c83c736cc2848fbd0f9a1c14858899313ae3a345c18b3680ff23c443e850911e61f743b290b717da1e344768047987e1bcc4608d9303c6021402385a711e2065c12581e507ce2f943228690808f01fc2d385f918f6233c023407f80fe12f4388901f13ae3bb225ec8f10de623043ee8d93187e1d94284807f0e223b9c4eb84bd0f122ec46188bc5033a29842c28e6a80ff23c443e85090bce1ef42fa87c100fd03ce47688f10e2a23c416384371b6610b44798b5d16e2394c8278b1f150a2d7c586903118e22d6c4a28b631752291c5be8f8514062dbc5bb8725172e266c3e58335190a2fa42a68b050e7627bc5ff80f31956388c5dc889b186a3c0c610896d18f232346fe8b9b18f62a6c092884513b22c445908d010d7228bc1d087211a46248c283833312d617845ac8d6d01fa141454f8e4a973723c421b82c70e4a03cc65588f3066a2d746428c71163e2a145af8b0d20622e5c5018b5b128a2d8c5b78b7713363c0c4b68c79191a37f4610907310ee2dc43b78771184a36cc2168e53209e2ea45238b7d1f0a1f2c5f4854d160a1cec4f78bff1c462ee444d8509186a39b46af819f13ae1a2473f849720c211dc5c4853d0a5a33e469581f70f6a2ac467f8d6d1536024435c8a9f1a4620d25b8c8f10e2a23c421b82c70e4a03cc4798b5d0a121ea43e087cf113610b46d987bb07de0abe3f1896510ee1744425884d074231ec6af868920b227841574b5f82c623c25aec2c711e210dc39280f3094d226e2088097068f0e347bd4189908a2762079c42d1b6623cc6a782a706ce0bdc1c082d505ae0dfc5ae83c71cde08346118cdf0a46) (ReplayFast.packedGroup 6 0x24f47a3422b845623ba113c8ef1c1e0882100c2491589071e0e388ee83c7323400d8f68838f08b411341939e6223ba0c7c2db1e1d06263a88e30827b291c2a64125847e1a4c0b640f98bae1744163407f91de273a02ece0920cd012e24d8ad0804f23c403f802711ea012c477805d01bb113c22680bb8e2a040470f85cd0baa2a3c521879681231d346f9405d91da012c013805d125e23d202ec04b004e23c447a88ef034a08b45ca80e0809723c40258efb00fd014e42187fb1741012e2e88af7004e23d403f88f100963f342258d370eae1d6c8678c8517522d6c523894511e201fc57b804b1f9a2e5c8448b7d174a1cec01388f51bba02ec21080531316067c8548c6f13de2d8c5b78b771406266c3e5868b19f230d458f844b05ba2c34818805d15b632ac71183c70a12357c34b86891a6e26f4219843f1a660ee44768091153639fc04c8845067622e463c8c8d1bfa33fc35c8d2309d617842528bc91a422c945908eab162230840c44053804e23d405d842111e201fc57b804b089634dc4de8ddd12de093c35588ed18f602140ce8ffb04b2014c0e181c90a1221dc38a8d33074e0ee40ca8ba31b8d02ee5d48b5b148e2514478807f15ee012c7e68b9721122df45d2873b004e23d42258d370eb61d5c6558c85186a2d8c58f8d0b145e433c5b78a0302562ddc4cd8cf918de36243d387cb0d16383460680bb004e2bdc478807f1f9a23d42258d370eb61d5c8678db31bba25bc7e08425033a14244de824f04b23dfc0fb81c3039234cc7f483a7077206546e340bb85ba2c34818805d1c463ba469184eb0bc212945e48d211d56343c610896d017633fa025caf7004e23d4478804b071a10846ee8950809723c402586ab1876125c47680270a122bdc06e807e81cf290c26a40dd91ea37745cf845518960ecc1cb83991dfd012e5428ba916b6291c4a28b7d0a9a2d8c7c28b050e76009c57b812b18de27bc4788cf916de2ddc47a8425140628bc6858509190a01fc61a8b1f01ce009c47a842515ee04ac478819d10fa142415382ed0cc242141d983a5072e04947558db311da3fa41bf80dd19be229c7b98d5f051e0a4411f828502620a0c025857b12423abc09740e799561f1c7558ddd1b6623b47f48a9b1a66308468f8c4b161a06541f48e65081e0eac1d98397073240c412d8eff01ce063c5cb8c03040225dc07c81e3032602ec7da8adb19fe1c846898768824b093c476837f010a337c79a40bb96b631e46468dfd059a325464b8cc316221e8c4ae405d96b62fa42ff8c95192e330c64687a313b6017463c40b7917231e202ec3211171009e478841d00fe0174478841d004e081c03f8f2111da01fc451841d069210bc47885d110ee389c05b807f083a009c4788e2711e2228c1a4842f0922174443b82f1010a0dfc63d85a70c1211a43c788a3069210bc4788877063e1bd40f340b793160be2013c41d11e201fc013805d8c7a228c1a488b70d5617443e3871520e627ac77c884d0d1215d2013c8ed083a1744478887700fe389c4518f03055602dc20e88f11e0601fc71385d10556228c43b824f004e067c32286430ce22f7c51e83c710962134428805d085a39fc737805301761d443a7879513ae125c72a89af159a371423682c080bb10744788877033e1a8c127807f1c4e01743ac888d1e46049202ec07f00ba10bc4dd405d883a23c403f80851c4e067c80b805d1ca622247dd847280bb174443b86450c8628f44258851109a28c445a89e10fa215d2013c41d11e241c420e85d111e221dc03f80271f12228c1a4842f049e389c6a58e6f00ba04f42848a0a827b06741bf82f1010a14248538fa71e26072409e8efb1e6502de26b819f0c8a190c5ef8a3d1a96071c2168e7f016e1d443a789d707a6125c5848e55135e357c23b853d13fa371427a40b79c4e135c32285d10c862f7c21b842d1a9621dc7c48a3d033e14246af823f016e15fc4eb41c791e23bec0e3842f084a26ea0e3c8f11c4e135c32285d10c862f7c6a58877147a212c45181c7010a23c4713837f09ae19142e8864317be352c78188771f1228f4425819f0556394c3af88891a5a229c7dd832507a63e5424e84971612208c68d8d5f0aa22e2429e85390ffe1e8c2bd877d06ce2b220e3c797038e275c1e9888d1f72414c24b8b091abe3e5424e88230a7a14e42a887ff1ecd071e2e888f110ee19143218a3d109621343cb8a3113ae0f4c45e88b5092e357c3019059102a179c2728d1a816f02141bf8e6f1cfe15bc24b850d0eaa181c5c480b705de3d840e38a968aff1bb45c944d79c4e174445188770692262c21782f9832e037205dc19f1cfe093c451837f010a02ec72982d705d61d542bf856f0c96275c5128b84817702141bf901101750496127808520a6405c40d40bb8afe3cca02ec24f13863594729837f010a31ec80888a7024a337c26b805d01c5009e03f88a3083a0d2421786a30d62174447888771c4e3a3c45a837f05e2021463d83251f76169c40f8bc509961e8c2fa841d0ba223c443b807f1d1e389c1788f89010a0dfc4518349085e093c6a589f3201e025c0ce8fa70a123ccc78984d7004e194405d811903920ecc17c45f5908220fc69887ff10021c643e88c831a5a1e0206ec0bd06fe021406e8e808aff021450789d081bb169c06e86028aeb14243ac812088db))))) (q (q (q (ReplayFast.packedGroup 6 0x41bc3a88502837723c40a088f511de067447680cb04aa064c12e81c7009a02fc0a187150cd20d2424f89c0828323c40268765019623b4253825d0376032c12e8a3f07e20b5412a836705ae0544042901f1c26169c7bf831d15d2050481090772069013647883f10196182c47a88ed05b6104412a819d184e10944c0808510da1c548358669009a41dc4b585f7133111860ce8425188d0ce612a88430036200c5ac8057067216a47ed4303833a0c0a1f8c8f307e223d471684610987190c32288f1173e391a230c0cb08ab1d643e388f1173e41ac230825d0f510fc647983f111e20fde284819d019621b438a8ddd1df63e3c334808f076a175c83b8a41084a311c47643f1819623bc124819d11e609740c9822d028626dc05f88ed11e20d260ce87c701961c5473c87a90cd2198473a9077070a10940428f70860715dc09f882f217d06ee74786450c8631f481d41898fbe21ea0bac4250605032e04a802680ef2dbc50180ca80a72dbc7b4805300ed025604a80df8ba221bc41f8eba819b23bc0dd80b50439025604a80df098632b46a380cc822323c43ee8c3e819b232c71f8de1133e0fdc37887ff17b90256402809501be138c32388f5118618b46b387710ede21bc5478628812b33e461a88f108aa2a145d48b0d09c241542a68a9b03120cd46428b9911de1d7c2278f17195602ec6108c7117d615e47fb8e0d019a109c2188af102ea2e94732834915362c3454280cd0862109c57885a911de1d7c4ab845511da06245cc904b1ada02541f88613163d0256066818911da2e645428ba9161a138482a8a9b0862109c5788175174a23bc3af844f195633e419a8c8511e202ec638854d1e2e30845f585791fee383433483cf20d6175c5178c3508aa334c3e584371c4604446fe8c8d1ed234ac1168fe501290d26685877b1c4610dc7ad83491a5641e458f40cd91de1d7c2278cab19f2062419a8c8511e202ec6388b9911da2a6c5868a851752138482a854d1e2e30845f585791fee3834835886d186a115416d80df019a23c4477906b08aa062430488ec819b342c79c877b1c4610dc20887891eb6033473247899086006c74e85ab1e1d03365d28175010a109407c8aaf177603344534579986a23c45428ba909c2415439d8bf3174a15e40ba46098c1203e23bccfcf19a51d7e0c484550aeb0b6c621445581be38fc22a411181321a6c3bc40df81be411c477811105e3113c2ba411191de0bc412480df01fb064c82340df87fe2014478878117322a145d48b0d09c2427c5d28c21186a39943af8cab05e223bc0a1818903620b6c21281111c4610dc3bf88ed1daa3d7c0bc8a9b1e0a2abc07e80df019a0b1a3bfcc35198e2e64477844119a6133483c877e822323bc0d88b99150a2ea458684e1213e2e946108c351cca23c43af8cab1e2230b41788cc703120cd4642860b11da31b454d877d1652080c33b8cd30af204423c0cf5d11e91dfe12d8b588efb342c3bdccf9145e026477487798e461c943b4c4a50bc11d7e12e82f08ea30d9c3a842f1900a0bc23a8cb3913c90be658f9031128a110465382f885e30bc482388ed18ce15d63a788f085f32c7c5429031128a2dbc47c84410aea0be23a7ce3f20d6173483742f18e9e2c7c5cc88ef031223b4633860b0362092c042842519e2039416d8b0d20622ea44a28f11213e2e941ff8c21185a28bc67c8cab066a32144788c351cca02ec6388ff7074a383421b8e2301321c8c2f084a50e4a3ba434d8d0b20ae37f46768903191a35b45ac82f08e9f23d430542f185e23da203bc8f1150a02dc03b8f6885fb04046f0418991e2062438a88f302021c542bf8dde816f30d405b418991de062447a88f1034a062447a88ed11de113c17e906a831323cc47888a90e9e06247ae474f91da23c463383108e633a6c30146298c523b4a088cf0516de04442208b6d1732010c58f461f9162187a1b9cd210e61061614c88ef0536061211ec373047a4202398cd25179113ae69184ea8e4b348c3e247239a5213c235cc9ef0d1519de62a8bfc84072fec5fe417582ea080a035c06b11e5124624888ee8507065c14144d79352135a09acdf9026906260c488f485fb1744741400f801e0bf224fc49f11e519ce582873a8ce32e94844873a8cc3113c06a465182ba34ec707800c8c97373c3ee8ee70f61187e3e7885111ad187647785d11bba2e3470f838d20a1184e0e38609817202566ba80948beb0ba46b542c1889a0b022bfc8f311661d5c6ed4575a04a2efa030c2ed00c23fb229cc2591711143642688631a89140e17b8f0e80d701ac0cd828e89eb092c0428d4f1d7e383a272c50309a9135e3bd877889ab11fc63b41118222251222fc0b908bd12766ba822d144112460cb81eb038a25220d0c49102530e4409481a11f5d1246707845f0a4511b60a188f3045a3c3c20a841703aa41b2234c0bf0a1228a222accad1b8510e671288f4886f321419a8be8883b24d46b3846f138904fe091813e88370214216901c8813272421c43d391e6228c3bf43a59eb60fd442187fb174211021a4cba909c241540ba8203174a0fd47ad805307e10be60ba8b7685e3110466942ef8b9a330216ec8f5114a138a166c40908363062160c8ef0d561e7a09fc11b027d0a3e0ed83131fce0c3a142c82d1e350a0e116907b1a91096e00c80211822) (q (ReplayFast.packedGroup 6 0x388c0658dfd01ff32347b48cd3184230dc4e388531e962712078c249032e41e40268077977a21f442188031a56080402b8427124d014e026814f02c6010c16e804d078e065c11688ed0496375c54d8337195603fc6388b0d063a014c61b81ba80a73084029871511ea18cc2e88fbf209a227c35186b10a120b02029c07f058e014c22383ad076e02e45de819912d6383c16c8ae904f20dc42364053963e2ea4270905516f601dc5bc8cf9066a30d40218c85009a2e641638ba50af20be427a8ff70f96334c6858e0d086e014c71180f0866f0c7402683e711d903fe02188f51fde03fc476431d808623cc476830391ea0bf471380ff809a053c03f80ff058d0bf66a5804c837723d485881ba85831c54839884d1211089e80b83a1103d081e02681cf9a9e25a20ddc8f5114a0bbc0c2c8f51cfa4032078cc8d1bfa032e6898cf9145e2412021c04d0086025c4fa88f1009a010c06580f1028e2e7c026844d11de17440c240f1809a010c22688ef099223c4065804d177a10940ce87c7008611344778509089637746d98f71070a34ca065c04d0086025c4fa804d0086113406580970256009c3e388ef0a1213542bf82428197067402180cb009a0b0401340cb91e20134021844d084a23bc225896f1a6e2e7c7a18db30a1223b407880268087067447881cf019623b4026804303730e5c1cc8fe9044d010e0e780cb008606ec47681b90376073c06588ed1fd2081a0dcc71f009a0a9c15682a511e610446b980251fd223cc2088d730682050402681138372044c43685a511e60b6c208894108a6283468b8585110d081e479841105b6101c20f840b009a23bc1108159017208ac5ca8231040e01861de83d100c227e2103c8f305b6104402680fb877e2994030c86506f60dc407d901f00c1073e478804d11da032c02181bb11e605040e7812a830b21f42d2804d030a3b620e7c04d125e1aac2d28509078e2ef447982db082218f40428c3114be221c0c7896b209611cc37a82471d762c8a0ddc8f1019601340e78fe9028e010c7fc8ddd169a27a4284871511da1f1c591886d05fa2e7c18e839707320ec41d58207066e0554021804d1bba16a47f483c7177a142447680818ade176c51b8df50102297c2948425114d05566fc80e70376176473d83031bea04740aa8a6706c6404a19bc04d064f051c1e389e90b3a22bc21786f50dde10043248ea71f02103c19b8a36863b073c02181619ff20582073cdf901ce1492103c04d00bb0eac1d88399072e051c1e38ff91bba2d344f48509173e1f1c1038df903760c0c51f836d02aa299c66f8a3706c63ecc2b8817f00ea04d402e8542860721b438a8509173e1f1c6998165020217943ec8b0b0b463d6217ec8ed0196094402681cf008608a67fc8ddd08be430c05a81d1946e312a0e7c8ed125e01320b2c7150fc60352065c04311da01344978627004d01866c28113031d010e02688ed00c210947be83c3011e059426488f305b601342128f7d0786023c02181f3010a09547f8825b20122ef406581cb878e08f44b58f471ee20dc44fc8923070605fc0fa8e8482cb01344768061084a3df41e1808f02ca23c47f4804d038710947be83c3011e2ef41e381471bba021412a8ff1078610942008f71037a103c0e1838306f63f7a0b2c8f10eb2013404acd371bba11847f48bbc811f1094794822703860bcc1cb840680c323b40428425009a05944768061011e02520b2c8f302563eac1cb8399004e0134097cfa90496194470781eb038a08a204ac04d02561f1c042842511e2009c044cb9f1b76133c459869d0b2a05942dc89c91a9a025448584b7011204ba0b2c085084a23bc12581eb0922073c05c80b5146e35ca097c2591431023e03088ed010a109445188f1004e36ec7d484cf0d3a165404781218496242c0f540f190fa01341e3868d099e0ebc078406191da013403f8061004d03c607881d5039e07440b3892104b205942e985a70e621a0c24b8d4c81e3092c0a7822d039607aa065c04d00d7051c1e38bbd11e60b6c208901f00d62dcc7b28eee812b1f1c3ab84e51485023e02680251cf90186267868d075e23c46d985090f8e109402683c70ba21c546ee88ed1dfa2c8c453831f00c20e641c683b3051a0a44098808d1d023b92046cd1d025d01866ee8509084a047c1fd80611a6d017608e8124809b032c026808d011e0254284805c812b02545c140cb811a23bc065880520f10236402808c80e301c444589731f05023657b88f111da0234078808f11da0484065408d809a1bcc4658bdd0cd241ac3a78e3f0ffa175c2e6820901190486477822d024211a43c0412191de050c334907712d635d438a804d02420e0c1f7837b164639d459c849f110e2ba447a8413082a105c4618ae702fe15bc7bb852282431e0447781430cd241dc4b582db1b7103c64768095009a2e04477802717c602ea047c8ed11e61f1c04a804d170223c4013886d0e2a2e7c17e86691bba142477d8fd7011e03c41da8851098a1d6c31d810106fe43046b087bd17c6021c3f187d9037604842db87a112c23f7419342fd812a009c47988f1173e1c540268b8111de2f8c17e41bb91de1a843448d6e828310bc46188c6809b23c40dd8509028223d41f88411009a032c476825510da1c543ee906b0cd21bcc16d83f7011e0ed42eb90770606) (ReplayFast.packedGroup 6 0x14343e087ff0d4617e4279881c856b23c443e800f02220b641214239856a0d8a0ffcee903fd089e02188ef0ba226ac0b241ff89d632c41134165808623bc0ff88f502ca394c5a4422786e61da20ffc04311de23c46ee816483c710dc0f14165808623bc57b8239008623bc47681ff1fde3f0c212868f010a21bc2e888f10e2a338406a81651b7a0e143ec824f0d460c7c2db86f5033a089c35f423983fe08e44788b9f008623bc67089c90e9a04443ee82830a4a131c166871f054e1c0a166c8f10de60f1c01d88b310fa316c15f84d705023a4c70c879a83c7334c64281e285071f241b787a88473010c47788f120e223b416688f511e207fc02188ef0472010c67088ee84731a346a08efd0c5e18c4773834d11ea1e1406a8385084a36e41828c1883ff010c4778af7059a23d402188ef11e221f447989c906e2067c31882831dce07fc02188ef139223c41b886311dce23cc166834d0fba04446e787ba83ff36cc2128c1903fe010c47784c883ff23b40db81ff054a0ab451b83b7171507fe0db83c70076103421283751b36371413e8301060e308c6dc8eb307060dec56482d311fe07fc11c8f9086e3010c1b1c8ef18910d3647a844b13c623b21a4c8f1022220ca166c0431f510ad631786310c95012e437856f0096339a141c2cd11e9010e02185d111e223b415a906b0c660a0c19bcebd1d410a0e02185d111e241ac4378715207e23b405188f306ea03a402181bf91e21c544378ba281d308cc01d814f1d7a171c64c80e900c6204c17d83b7055a06fc6a4404391da0ad447882831eba3af40214283856a23c41198043143a3d34476819f1dae387c075c5d71f0d010e15a90470c16010c14188ec808723cc03183750086053c1e3803b0466204c47680a31dae03a4075905d037d0a0e750819f1dad078e14183d903c503be04280ee85b3416c47840eb855a0a940d78ed711d901a6156837501d2244403480c901d60b6476042b5866e0ad457b433791ea0c7675e88ec856b23d415a88ed0607092c051823305f325c416ec8f101c1019e17a806683c7321463788f317d217fc0f18a44856f244417d42b591ea11348498f4c850731bc1fa8cd318de23cc5f485ff0ece11c20dfc1ad035e244481541a191ea229421c413d801e411c476804d089a014e0cb800f009a053c1418052824f1a7c30f400f801e23c2029c8ef045a053c5ca404390de16f447a858b114a21547228d450c6e3982007c05311de010c47a800f012735ec3b8876f0c7a3cfa007c05311de3fa402988ef008623d40df81a111da09540cf8c27024e32ac0a88d0b17523ea45ad8a4716f604f45cb8ba5160a280c5b78b0d09c2321c4cd8bab190a003c63888f3066a3fdc43e8199067230841fa8be91c462ee40218c85186a024a0dfc1a1009a0f1c02988ef0a1206fc0faca5f047e35020dfc8ed010a068412a800f11e601340a383c7008623d40df81c187da3df47bf82d902ee3d920dfc05317aa01340d08bbd001e23cc4b588ed010a054412a8147078e23bc092887d11e625ac02188f500a623bc284842f07be10744438717166a2c8c0bdc5fb152904967bf817b02ee04940df81c120d105ee042825511e62fe4491857d1e6607ac0bb817b03ea407c1c1837b0735049e0d088ed04aa003c479804d177a0d9c51f82f7056a01960cf8c27208a25ac294812715d2019215ac1a111da003c0268bbd078e010c47a80530427084c0dd8a5e842723cc1b382d70a0625ac1ef8f92837708fc5ea400f809a06845de804311ea014c4778e270eb238b4791819f001e23b20d0c04311ea014c7d480268333191432190b115a9024e7b680ca801f003c6238f7d0ea9014e0b18093008623d418e8053004e23b40cc897b0b4a21f402681a1052e1c5c24b81bb040f1aac6128731112a147c78a41bb863a014c013809311da010c47a8197140633e483c88c303320a146958bbf1a1601341818c7107ce32ac5428ba916b6291c58684e116fa0cd46428b99174a19c47fb8e0d0376084c54d41a1809a094c042804311ea08b40cb85a5118606644d8882f1ac61bd44bd81590606001622f9079177a25ac43e8ae7131a2bd4209841d1dda15cc7358f29205e25646c2827f000a10ec1bd817f056d06666ba804d01e3353c0d04093863a0cd46428ba900a62d6c09e8a47161a13845be8a0316de321c47d86730086009c026815911da0c0c6388ff708be081c68583e71956065c6e4825301e241e45de896b078e33e470681bb0a12024c21d819904f31c5c2e78f15112a12740bf837115d10666049804d08be081c1248d75032e21f41d6804d177a010c02bc8f5033224442918581119a275c02b841c81271424042804d08be09240cb83c7177a05647518093070a26e413c81ef8b9e3c5444a849d02ee19d40f7427985ba3a8c0498509010a013422f8207008609241818d7507ce23d40cb9079177a25ac13c87a505f203164888573018a10bc15a8ffc85f308f4026809b84a60214124819720f22ef44b583c702b21f3459c8ae91dfe026c7688e1685bb3a8c0428d750492065c02682c1878e2ef40ac8199069a383c488817b119a07ba15ac6ed056a1b4213cc9b9070a021443e82df0db20fa403dc07b0c8611bc60541bb80a6013418e83e71956009c19a887d186a010c47a8c851732071c4cd87cb086e))) (q (q (ReplayFast.packedGroup 6 0x27c0a542598e2a025c0289070844f23c4436871503fe20fa09ecc23027907fe0c488f283af00ec11d88f3036e01cc1ba90992129052e0a5813c81db01cc07688f4836f004400b82d282eb3cec0ba4165945a003a093c165024d004e00981fe8323129c47a4189802604aa08ac013183103e60098f1c81e7394447a40b3802624b204bc78711e9010e0098d90806f36cc12c40139d76004c01b85d71dd500de009804d047600dc08e8da9133d00de04b88ef002600dc38f9066806f004c01b83cf012e40d44774037806e23cc4518013009a3e8401d8043057a0a04404809711de1d6483388ef11e6228c026871d0e3620e44eb87c70a121ddc29d867a812f0ad4009831111e1010e75d8043006e23cc3e488ed0026013401b88f30eb202cc07c8eea8087004c01b88f30eb201341b787c91b8100de009804d006e23bc1ba803b008500de47680e30026025c026850906ea067411d8115082201cc01b801d063100de02683751fa601cc01b80a501e623c208ac0e3002601340398411033a355a04bc013009a038c20880731b4608ec16d88ed022a009475b803b012e009a08ac01306ea013204bc0e300260134039819d2149009e24190b8804b0a84189401380a2004c01280e3033a009c4778509012e03bc00784251b6604543b88759111e30944798d41157623b42088073036e093c0eb8eef202e04742b78fb0822b004c01388ef11e2142401280ef001e1ea408a817d8c8a190c4eb8ee7092e14fc62741158026009c4778509004a03bc007811191e235042a087a881df23c443e88ef0eca044448e818917da1ea44eb889d104e35043e09058804f009c00780cd80ce014a013c0ef11e623b412588f1004e0644683402791e20ad404b80271c4e014c0ac80cc81df23b42fa805280cf02a403340e3844e049a009c05101de009c08a88ef01c6004c11788f3217a40a40af80ad07f10456478838d012e06741a08e2711e503be1c68097033a0d0447980e311de1d644768dab18d9038e0718eba8027004c02940e391da038c4fd805281c7009c47682b5034a025c0ac8fe304a2003c85687c71381014607189cb00a103b611d811b1a4e2ec438740e391da021418e837f00a2029418288f50476352c173811511e60dac16b807321360bec195876f0eca1dc43d78c25203235047e3857b049e1aac78680e301de14a40768c0b02f90cae182831d1ac905f6052823b06d601cc84d837f02fa111416b8c1b184602147998f9314da0cc40178a350d26356a17dc8f300e608ec04288f51a4e25ac6fb852900e2406208ac05118360b9c611823b014a23d415387591aca0c0431e86430c8a0d24084c10911ea045436a88f0822b23d43ac8d650c8a190c4eb8d87184a120460988f082130f1c1b7803b1c9e042447a829b1cc623c2084c9d70ade148c3eb82fb021204cc08a908712410b9e02888f5054e0bac17387591aca0cac03a807302760d2608b805082771ddc745813b1b963c8c5d742e786920bac028827b9836352c11d808506fe029447a88f306d601cc84d827b11e600442c087650ee21ebc33a8c250af60b9c3198b9104b236f213dcd651a4e25ac6fb827b06290cae3ac858100a208ec05282a70c86191469389d71b0e30941b88287847602141bf80a506d6426c4b58df70a522334143908706550dc61b8837386de426a1b8c75900a20dfc1a2875905d601441a6d097050e1f0c509847d07a6390c21a878306510d162948df7022e0d1443943498b020144042837f014a23d40cf834911ea1d64180434991e6302c18087650ee21eac3d78965184a1bd409d88f109123bdc43e8fd8863b0144182830791ea104c05288a51cb2228c479823b06d60b5c3879039059a1c4a182c051054e112c7a288ec8603067c0ce8d6485cf0784526811912d63b24291813b1c9106465cf8e951f4501c60c888f480a301c447a800f11821d9417388990826372c47981271d3e067c4628ca906ce009c1e382a711e23a5402489d70b021b6c02882bd00660c0400780711b960b5c47943019ef214a4476812304aa021481042e784ba009a038c2b500e10b6638a886d12810b4e47982e721390b36738826f18290a8613782a083231d94718405391da06442268053063a06460c888f1056a02ea021c04d1e9a010c0d2822f082201cc4e680c9011623b401b909b0631064657b804d008623cc15b83cf10aa00ec1ba9099032209d60568a3b05ce41d20c8c8f3046a0dd40218139845e273403981a51eae1044064808b02720b6c75b8699054241046f1829504ea09bc221840511fe064429442b791e21c544cf42b591da0bf4121c0bd034a113c63a837f05563d4a11cc4231cfd06867ad8b51186a1de209fc3c716c104f611d803b078e2d846ad82b7080901c60388027824e009a038c0710dc20132038c127004e23c400780711df623ba038c8ef027a23b4478804d11e6049c20882e306ce0a9c007903d1fd201244178bbd078e28fc7bc8071027e14a209ec04d13e9049e0268127017e142447788ed07e5049e0079047024e23c4007804d089a112c47781110471049e007804d034204f409341a191ea3ea40a7822d0342003c0888408834306840cf8b9511d9049e0078111024e0a7c1214127856a23bc4e4800f069204446e7868d11e21f7437985d11fd6187409389eb1abe) (ReplayFast.packedGroup 6 0x16e2c2805a84d316c413440a791a2029c55c83d1955e2ac42b6418994de146c53840a787a22bec54c818915f62a641e880a70fe22a2c53987f514aa13443f586cf142a1f4c5028915140d06265428a8903121fc2053ca6f014e29c21e8c7f91549068e06081a305cb15c41728aea877f1264434860287771abc33c43b98a2e19e21dac9c50f510e9e08e823b02cd05d624c88f082cb0e9c56e850b0cbe0e84570866b076a05d40b2866d0d961b345608aaf158629bc3698521149229741dc8a711562294c2a743b994d629645348a7f1522033c55341758c4629e40ba8a8c876b05d430087f315222aa40b28ac2874f2c7458d862514f60e8646987db157e1fe45518a99157a2ac449b8aae8737333c1508cd087131c5c0ef43858e9224021b8c8f10e561cd424783490aa21d0c48043498e821d1c2a8434389f211fc23c433b862e13dc27c8524865720344d6880e863b1adc2cf8602863323d444889bf112d0c5e2ad80910623159c2a84305882a07e40ee42fd91e61b7c3e1875911461dda048c55b0122155a179c8ef0d260bca17ac8ef0d5a18f433f42f391de16e427d81a085a71f9c16942e78ad215ac4f042d98fca1ef2169c6bd11bd0ad64b3840285431fbc478427384e61572141c76f13ad09ce4be855e84d722f435a88de84cf1fbc24c81fe84c313dc25d42598b22154211cc7cd03bd089e228821f8f9a1c140ef41e38932078a0ffc557131215620f1c6af09f6155a0efc4fd0fca1ed20ebc1a5043d0686357867c832b23bc11781a50445064639e87390aa1062e36e882b101505d60b28ac0819f2a64067416582ca2aac54c818902ca1b2c3668aab02ea296c5358a7d02ca1b343368aab02ea2ab45488a93150a29e453486e314b10626537893114e105d654c8a51124a294a0b2c6f90bfa1b34365866d0d821b145408a8314e229ac52d8a5d14a6292c51c8a2b08ba286c50b85548017235400541539102002a0a5c7f70015001e37f8006827b1bf400341158df6001a085c6f7000d000e363800282031b0c00540f98b5e001a066c5ad000d02fe2c18002816713bc003409f89d2001a048c4e7000d01e625c800280bf12d400140518966000a026c4ad000d012e25580068087128c003400987120022000c273000100fe1338008806f0984004402982160002011c05f0001004e0148000801f008c007801300f1003e00788ef00271424009400f91da0bf4007803711e1004e009809e806f0644009c0370046062400988f2806f0c14011c0510099004e4788053019a2d7c029800f11e201e409388ed012227ec488802300a623c40078b5f00f223b404889fb033a02140938715137a00dc05f80a1164628dc0218d43002500de4788b9f00a6003c5af80790eb60244212819d1cea04544de812711da27ec4888715007e054c5a78fc90096072401b403f946e010c2918013202214245914023816614240a980a1007e008a066c781009b013447880cd01c741c447740b3833a28dc6db804281233d5428f809e80f3341c4764053812223c2009c8f1031223cc009844d1a6e23ba009c053001e0624479875b0eae004c22688ef00f20624479875b0eae0b644784079847623c443687151616315c03c823b11e221b438a80231616315c5de811d18d604d203cc11d0a3e04d2029c0130f1623c2009c1ff11e21c5400988f10e2a1d5c3cb40138202113447788f11fe6003c64280e3031231bc22688ef11e223b4042842516162d6c5018b6f0b1e2a6c85d8a4716f62e5c5d286730e2a0e9c1dc886d1a160674219843f195630d411d8fe90e4e28bc5868c2118ae33cc732811b19f2014c0d0833b03c6334c35c8e2315b602640098dfd191a3da41678df10036210c4a98ffe80a72dbc18b405185ba0134028834311d900960eb890d05b60092028c509013d008e02888f10046027c0298af700f223c2029c8f3082202cc02984251b66246c16d8f40816723cc039841105c60dac0124079813e1744792871500f20c1406a4079813e109401081951cea0bd417982831fd204f2029c09f0e2a1f7473c8d331bda23cc59c841100e60092028c5d100a6027c2bd88ed033a23c438a886d00a2089c5cf8f8f10960c1475e8851109a03543ec8425010a05d401b8abb1f2e248429c85a70e52206c3b9881f094213b2028c8ed04aa23c443687150ba2027c071819d04763e7c4798fe91f1e212c02883c7028e00ec52780d502d214a41c28425125205cc03c4053813e15ec476819d083623c438a809f033a41c41c680b3013e03e4478871510ee052c071857b0ba223b44fd819d084600dc838805302ea08fc55d83a70772077c1f1816511e221dc2e88715033a08e432687731746062a0b2c18911e603541c2842311da021418f86f5202227ec0ce8e6f090636343e381650f66126c3ab8ed91711077e7348fe903bd02ce6f580b28297108c0ce87dd0e061ec43b1826b1fad03e604f88f101f241c204fc8f104b21e044768259001e3c0c7f4812710da1c547c5803b01e6027c38a805101db3f2c756409f91e6027c013c073215e407c076823b00760a941dd8d5b027e009a076ce1d01d9049e11d811919e903b6039823b004e120c6ad81a91845027e479812700d308ec01d80ed013e0a941dd813f090601a204fc073047600ec8218c5b121a09f47d280c9004e)) (q (ReplayFast.packedGroup 6 0x2d1c0c4839a870b31740c48b47070917760c485dc881f06245a3840e8ce3062456c466d831229da335cc5d168e062447b466583122aca32fc18911c5196e0c488d88cb306243324657968e062453144d7968e135a0b2cb4702ca28422f6c03d0bda059a32ac6430c8a28f478045f38b3620b42f946538fd2120a310cb4718ba062447545fd891a18842fe465189320244567464d8fca34ca325ce750eb20c52324c7e509cd191e26e8ee68c5f04b45d9413382660782314c0910bed189661286af0d090afe01c82be8c47156c2978b08834323bc0d0461f8d5e100a30ec2d711ea113c621403186ea00c230cc82b102113be41584ee8c271f9c645461183122a641e888d889c3062427083d08c13056472e45ff889e13ca2f9c81f136620821acc11d101107fe28d87cd05b1054e16d8ecc801718246ef877110ee20fc2eb8c17133e17fc30884890c16002c60b88ef032e18246ef87710c221f942ff8877107e305c477852111e612243058355126612642eb81fe80171dc43f287bd001612644778877045a201c4aa824f089e0d641a985390ab611840288be51ace0c7c37a873702a60b9a0ffc8ef045a089412781ff08c201445f285f312c918463048ddf0ee2305c4778ecb0a3602f42a3460b8912151a1cdcbad07362a1a1c2cbad0709103e5d6840e8c131f9437684828c0b2274242452189fa1482300c4fd0f9a1ef22ffc29d1bbd17f62e886af0c0d17e659c871503bd165e192832305423ac22c3c8ef04920872066c5970b0e033430745f791e21f9456745f591de113423f45f38dea12ea2f2c8ef0b960ee22d8c34f053a12642dd451d892639ca23fc8ef1a1a24ac23f447789321abc23b45138d6e1694329443989be155a1c8c51d161509961c889790871029e2d88c5f014e2cfa12fc25f04ca0c52287c50f0a2614922e4c8c91ad1170e28d8e5e8b772a3c30144b5893212d22dbc4fb0d0916d6477822f147627fa2a4c07303b10d0e14d834289e723bc11780b113fd12d635b8bd88723132c2b2854883ef228c5e284b509e616440fb438f871e0e442bc43438b920d0a259c8ef02b212ca214c5b7120222b44054409881210a21fbc3f7085116ce1fb8c0887430e8459f45b1814e2d02280c39b160d0e161c28be7109e23f454e439b873614021f9ccb907e515e6060857889a313ec26845af88a208bc0588159183916b637689e7132e208a28fc8750a3d131e1ec84c6886713ec35285690ab5028621988ee808b011405044f9892613e2285c50b11dd168e1fc8ab48b1f1f1c27e87b68b0732dc1f9457d8932180a2bcc0c30a4515de05880c88abb23c424186eb0081155622787ba828b102460440a181420514673454f993e15362808cb30735152e34989a488fb185423e45478e2a1f943d8454596260e122a1c71b1615150647887e50a7712642d945398fca155a290c7e50f8e1ef228fc6bd1ad1145645284b4806300c415e450b844a24ac10e44f98b760d0a271c4e311dd0bf603982fc89eb1c4427244f3914613be4058991102113b63788d708623159418844e98ab626142af44e78932156a21fc5130b86125421f44e58fca145c3d844e38a2e0682204ccbf08110e166758cbf07090e6e65f839a87f323f41fc43a191fa0e821b8c8fd06e1029e47e80a6881f213c47e8be7081d138647e884f1155135e0b28b6a87e732fc1f943f7997e32f41fb44d58a221dc43d844d18d1a13021ddc3bb11dd131e1ee848d062d130635785d10d0912ee478849910fa179a25cc2a30552148a111c8ef045e088a25acbc5101d07de36e855080db01b40fb81e0836718cc0d984b3849226da201c8ef1abe1a0428989d682cb23f42018a5707420592256c8f10fca0102255c619161901e603c805f0aad0d861bc83608947149454784a18a2a124c58444918fca23c2244c5110a2a1492242c5690ad624021eac551091e0c5a020c8f110ee12645478ace805b159426c855c805700b4020802a877b0f541de426189ba0982241c8f110ee12642f344818c22166c302447f91de0924649447d8c221542134c2a9054606ba082c10504d111e626e852481672804059877681f3202407c881088e3137c6b040ab815602bc291446f90c22134424416984da2dcc0b4446d914623d420989dc88d313642b285628053306c536852300520762230c087010a155a22ec9010b6e2164406443f890a2c2221cc4cb0aca151a21ac4d309810916122825711fd10ce35286871abd0a2e01780af028a00aa13bc28b04ed106e11f822d05e90ac615882b30a45105e6518ca5066a32346378c78870b33bc6628384881f1c0461c440d91de173c35785130cf1102665d83f682cb05945a2440382ca2d0a053c0a716590e860538b2a82cb029c0b28b2e86e30dc458a40a7880629d447488e1014e0e8456f440386e22c621fcc371162d0fde66683f687e7332c1f9439b999227b41cd8cd687ef2f441cd8cda87e72f1c1cd8cd8870b2f0c1cd8cd486e3236c47380a711b90d2632a88f10cb2196c32b83710dce1544247872f06920e12080c6a90ab6040430243f191ea108448343ef91de053c5ed43b991de1abc1dc43438ade0d0a169c5f305a509862b8826084d717cc13543ed91ea229444943e98a8a260c2a5422391de27fc4a3822287c71af42f9887f0fda237a1e9c5ab0b69) (ReplayFast.packedGroup 6 0x434322864308c62b8a086c16d08c6021405a80b90a32119447982b50dea086c10c82150422082c0c6842f021a07ac4b2838306f623c41cf85190bbd118e4788519056a118a2c8c5bf0b210e1e1c386808e1302a451d89111c390cae19585508a3b104c208881111e620ec06a427791ea147413b842111e60fec6e9468187b21a02130c75b04c1121624284e88df303543e3871d1aed120e73a82db09051b8e43686f90cf9163e3868ad28907163c47941f7886a07da15ac8f10e2a120a13bc8f508420ad2061c6e311e9030606080c30af209f413b4671905619c2379c379065119c6416802c88731f8435788f10de614e424c87170e22137c21c84d30a490ef62e886af08b2109c43b8043078e0ef232ec8f508460ad22f7c5950bdd18a63388af2858709fc16145f38cba23d20ffc86f0be5004e4e281fe8003000400985228bd323c424c862888e31db4238403d807a17a40b344778e2a1c9a021c47700851c0604380850dd71abc28b8538809b02442ad804d0aa11b461408bc510150ee6477819f0771183628b87e50121123624686150c191b360ce89188cbf051c7e4465d914a270a022c2b30089188e2498622835f23bc0d7847e8c730b5c674409d8ada027230bc19d0da1134e24c887d12e909ae43c826a88af1f9432e44458bca27121bec44506f909ae3f6826a86fb0df422b44bf897e134c6b045b789fa1f8413945438a4a124c62743a187422cc40538371161a252c59943518a860d4213bc75504ed161e58585b68893197c22442a383360a8a268c63309a114ee30b88f48a3b18e447a435f92de1baa15ac8f5056a0fea1aec5cb0e110d5e29d88f086a3176c58585d9148637ba172c86d0e0109a615382688553147437442a381060b92134c71f1cce23c443b82a305520d441ae835706be1c7c134872911ea109436786f5107e23c424c85cd0bae174427e88f11bf608742c3824f00961b32394c26911e20a8c154835d06be1c7c60b82ab001617342eb8dfb043a161c12784fd00951ba64e286008dcb2f142a886e913291816450860484df09bc479430f90aa0962137c411033a23cc039830f0626355c1378e688c3f187c477423791de1abc11b42c591e21b944da872d0e8a0b12393c5170e371f9406a47138e9623c236bc2a115f115261178411034a1522276c6d709d91c26321890e86170a841854707889a23bc2258707089a1b7c4778d9c8e0f1b7c44784e511e11b7e47783b98ba20ee2363c6df0a5100d61e480348cdb23bc61283b88cbb1c1472146578d6e13f429c45b7947a1a82224c4e107f22c9c59d8b650cae19742db4035830200d43634325864a0a842f3443d887a112447f45b789c20fe45938b3b154228247268b5b0cda2bca2c8c6ad0c7a16da195c8550b2220b41954259978a203c30c82588e0738cc5d145b78d2616da290cee70a41040e08181070a5106ae0d58d8a8e031c1c7f046ff8a2e193237ec11b0a5109de13b85228df715b406446f98eae1d6c7eb46f78d5a00b2218c4ff086118ee477844f045a18ea29cc4990a710d961b283608dd70e641cb86ea8aaf13742ab46f391e21bcc3f484ba8de3126404844398d5e172c612850f08711bae4778579179919fe1ec867e85b3145c16c43f3993e0fca371c2db190111ae23583f28c5323c435787e50c511b7e01a84048dbb23bc0a785fe8db70f241ac468789fa1a1a36ac413114635ca1fec41311460ff2262c8c31e721ab4262802c8c8f191c29c404380861542369c659154118e617686d28c2f0b8c30b459991de050c68445898c7216242cc8c828da710841fd46bd924207a404381e28bff23bc0d285fe87430e845a940a7814e2d4a0ffc70503fd128e71984a28d3f1a7c47746538eb219f22f6c3cf0bd914762e7851c86870a5c1a145af832e16ba309c6bd0c25034624d824f01a2156a21fc709087d07b63298b00838b06740e281ec8cff0f7433f46d1884a3d1a33dc1971db50c46188867b062d194e3388afc82db23c438a88f10de6194a0b5c16d122605aa18ec4dd06391b3e47887e5090516c635b85b084cf1adc13346cd863e1b2e04384fd0a711b1e0b783588d8b378c4ff46c391761212360c8f1151e1afe37684ba8d6b123c27446b191de02c45ed46a5987a31422d8c59f0b6118ee47781a5072a0e4c31d4277897209da31dc57913fd07c603e81f084c318ec13044d98d5e15f2218c4d908611a8e6158c3c8a9b15347b543cd879a23fa005c71500150b0e162891705851a862878525092a2c2234fc6af077626846af404b91e2012c24c87e908711576058851b0a8d156638a884a89ef23c424c89890fd2156427b855c8ab3136c2ac46999c662f82347c9d709810fa6243856707d11a1626286848d13254417686888d072c7c34146898e2a1a1e3f287b8863b0a844788a8f09321adc133831d09b228f402046859ba200b2341c6650d05012e02588f08d0728242558188805b00b41ea468187ba0f52262c3d9084e1672130c4c504c1186636e86188c0f23c430380bf817e16c2218c431084e0c442b0897f005919fe18884c7091a19ee4c385608c0f23c43f484990aae0144025ca3d0cf5010e021804b0c0d19f638a85208cf723c424c87e901221572207c40f161d19e63e3874d09fa1f843dc46758e9a1f842c74189968e0624702439b98ba)))) (q (q (ReplayFast.packedGroup 6 0x23d445284b511de08cc0a188f1006216a438a81b31ca61dc43b7806300fa0ccc436894107ca05a40c1803b06ea36bc037811d0da21c4c6e28911076e06b42cc416983c623d447881b30ede394c18a8715114a165c6058e7d074500c647888f303c623d425a88ef0466050c38a81b30ee21dbc1f0803b06ea21b41f283c712823b0c7c8816900620edc15281ae87cb078c47a88f1062a002a1f0c1e311ea23c40d9876f0ee21c544298eb88367078c47a84b511de08cc0a181b307d90c560f188f5114a12d4477823302861d944e181b38aba06ca037c8f300de0ccc18a41fd9a0207f21d1c8f10fca125439941e39d7612d447781e3089e0e8c0a18233049225c428d80d509210e8e75d84b50b7e0f840f188ef11e60b6c1198143089a0f941d143e18bea23cc25a88ef0b7e0b6c0a1823303c611341f083a283c712d4477823303c517d64798411096a23bc2fa844d11e616fc0a182db04660e8e42d83a28beb12d447780c311e500b63f284fd005916fe25a88ef036217d4402451d8d761f9c2df41fd9d222f220f8ce0716b207f40f8450f894a348c5e442c3998e0b0a1cdc66b19420e6a280cc9f0a0110ae287895a85fb188c47742578856095a14fc29f05f906262768188872718dc1c944ed89c213b2161c51d1675060e39e818283230d9c1614183978a060c0c8420b8fca082a25ac4b50c36131647887e5017a3a8a25ac61b15ee113447a863316921dbc3b885170d1a18921bec5090fca131212bc25706f905960b284b48c4730941dd460f8932183a30dc5d10bbd105e6428417191e2bb45d3432591e221c4192440f9f9e103a2f6c8f50c6617ca2abcb270aad164e2288d6e87d70a841f540c79b9e031a0c1c593030504de3e689c5026d17a635784e68bbf23bc28b869e8bbb169c68b421d849e1ab410e45cb91e221f414f849905f917262d38cf08b8b1d743ac83fa8337066c6c145bf90d61722263c499098e139a2d1c4fb062d15f627090c88a732c7c29c45618eb239d44f444e189c22cec59e894d05b115664b583128aaf331c59d454b8a322dea0a9c2a10fba054a0fdc1fb07a50bd6477851705e9150e28b85e88a73128c5938b3d1ec62c3436944d789ae424228fc50f0a321b220fbc76103ed147625185dc87430e845b4416587420592053c0a716cd14660538b688a1f029c0b2418983122ada279c18915ad13b60c48b6489c313842d143f989c20fe215ac4fd056911262248628877b0ef447742fd869e0bf226cc50f0a85120e24188ee870713f41c14305860a23ba194c76506510e4e288839283c7078c477403d823a00f226ac63f1cf50366127808701b21582263c09100851306385876309d912fe47888770a8112d65b78a0316fd0d0e38c8342894719641fc4343892a0d0a250c6430d3111e62e584788907172c1dd44798d5e134a0ebc8ef045a075a15dc9fd057511a628b845688c723d41768e148867314c61a8b028803144426e853886a323bc2e288ef0a12152a182c45109e50be6039830483d323bc2e68643077507361bb83670c9904f647888f505f206740e682f90d2608fc23b813d0dc507364798e3b20e104f647a819d1c76112c09e41bd839a2e2209ec8f505da06748428425010a23cc478886d1df619f43718791173e1d6c1e383b306a204f421981bd03d23164200443390da0bb4212819d009e17b462385870b421362200c5a709b10be647a823f11de06c417c814f089a2e5217cc8f518ce23bc125823f02da0be406b88f5084a021447883d50fca1bd4241831e8437126410d43f18baa1c7425043838d6e0fc2194ce750eb20e0c19443f189321f9423443d59d761b3a10cc8f10e2a08621dec22d0d890ea63f284d487271dc425f438f8d062b5a1c1c32f11e50dee3b88624802f1dbc3124011802e004447a839307e10cee38f83cf0752267a0a9c42102a50c8e478849910fa172c61282fd91e21f943768ee70bcd0b9e43e84b485b3138455042b591e2126435b87e50e2a11a4567421b8fd2158a10cc8f10d9e21dc2588540842b1afc478420b8a1e155c29241e5871a2652018c2ad0061078e0d8859882eb01d417e413d90da156209bc70505b1043629784a2821700e409b805a818323c461a873f0d4902f657b80bd11ea0ad437a816d0436086410a82110a32082c060838d072e0e6470785790d5e131c2e8886f0906042c0ba8090821704f45e288f50b4a36fc2178e89080223cc28e86f90216043209ec42511e211dc3738fe90c921c0402188f303ca0c8c0bb8e2e821b16242a840c1817a086c10a9085017a086c10a85191922085410d8aef017b23c42e88383021a02f428c86af098e0ad424c88770ab6024406084630caa130434b84990dce0b9c1bd85508183043405e85190d5e126404888770706131c28f80c11a2e3e542d0859b0675030606f810d10ee174415380bd0a321abc24c855b0ad6024421981e3010e0e0c15a821b04320854108838f077a0f54085813d096215f4451889d11e634c4060884b0ae6283c38c84788afb037c408883b06ad118e426885105cd0e7e43b857c87070ad437688f086f7166c433861b0c1d04360b6810d03d7002c478410d8a320ad40868ebb0d5e288c3d887b50952309431189d70c4a1abc299818d8c9223c2086c51908ca0ad410c820b021a1914321893f0a32) (q (ReplayFast.packedGroup 6 0x175c6f189430106066c12781bc809f2c7c332816916c62ddc4cd838f1dbe30ac0608d291a1628bc60684f117ae12945e08d231dd20fcc235833f100a08645d08b0d035d012e2e888f1000211dc01988f511e221f438a854320a60f52024c87d0901011e3ac85208067000400bc8f10ca5004e33d88ee800713fc07b400191e2000483889f5000223c4838800118e223cc61a88f116b62a140b48b6307f2029c5be842b163e14240018b6f1f0a280c5bb8b050e7627bc0098d0b145e005c642833517fa00cc5cb899b0f962fa4024800111e2011c025876f09e9012e0198237000200cc023850911e2173c38b8f2b0d5e100c29e838880932a6424c83d10d5e0bcc02c86650c9218345868c2112da15b463c8fa5191a276c47283f307360e141fb87211a26069a023c5cb009223cc00082d706ce0bdc1538047078e00cc478887d13ae2f5411f8499077211e453089c51ffa2ec47dd8f0f1592079a024c8f3008e00041b382d5054e0f1c01988f10a120a6c2b785cf0e2e3c5479582bd04fa308c291811920c608fc30f40478002098a019c8f3000223c443e8509008e000c4788001009e00cc35788f311e20f9c3f282b8806723c447985090e02092c1f387a906ee00cc3f2404789321abc23c829f0c9215b47d2804700922e0c025822d078e23cc153836705ee14a401c8c070b8d012e02585330a5e1744830868e80971f9424487b70f6a1c5c4e240498a1236ec4eb8c72808f1f9438282a880670f1c0cb80bd0979005e478887d0a1223cc3ee8765216e2fb43c68439008d004e000850911e2004c35787e510ee174438a81ac802723c438a80010d5e23c40008013002e00cc3b78771184a14247368d5f13ae125c830853d03bd00ce478871511e20004009801711e6012428487a90f821f3c019842d0e021eec1f582ae809323c40008013002e129a019c4110e0e0d1a00bc42d0e0223cc6a782a706ce0e0416a82d706fe0bcc1e38e6f041a308c19e852317de00cc202818700920af414080f50ade275c02540138002005c47887150025005e478871510ee17442a140138006092c0cb800111e623c400980010fa9004e6a78d750e0210b475f8e7f0a46122c563896b0512413c8118e5307d5000e10b80010a1218f43558e2b188a30c41e388f311e206d4000863d0d56142447988f11272000c478871511e20004479893902921062001c6490802126400985670ad615a400180170e2e1c443238625184a167c34b83bf03f9005e3f285090f6a13942998016836b358c3c5887d0b4a230c37a837d1dda20845c783e7010a20bc5aa8707036907f630289d515cd0526479800116ad01667de81370c861792027cd4b043d012e22884fb0d5e0bf42c984df08e2149c10d4013917e0f8a000c8f311e223bc00988f50822069402588770e2a0004478804b1a5223bc00988f5034a23cc2088c71150a0fe45ad80a702d22e6426b8b7d174a1cec4f78c35009e23c4025871510ee23bc009839c809f342c5178805045a0cd416d8aff089e0ffc70f8e3f195630842eb85cd1de60164732906f16b232147ad8bfd17d2160c1fb864e800312643f284bf100a0a7c11682db1596113c2aa83ff1c3e077c4cf8de10bae0ddc1e7857100f23bcc1278887136e013c5648fc102320002025c9f5002723cc4788149059623bc47988f1029213f43f2849910fa0a7c0a780130e0e3e747d5824f06be024438a83a90959004e47788f311e2052427e87e504ce0a8c5c18a0316de28bc68583c718e22a141fc8b5b014e05a45cc84d716fa2e9439d89ef066a2d8c1e88a99163e199416287cb17fe08b461a871502c608641ea84bf039a012c58686f5190a13cc5f48edf117231e464683f307ee30340fe88ef029e1144134895500260d545648ec883fb32ac2a3854f1ca6344c80f8d231742141c0d785e1162214142a281fc8597012c00542a390fa1adc461868484cf23cc16588f11a9e39bc133821f085a23bc5c18197078e13f424c887d053e1c541ea84bf039a151c1d488191ca616ec80f824f0d662b1c1db8ac884cf23bc0cb84510af20a8a025c04b04cd0b2e0a4818391e2195c26e849910fa0b9c14f8a8e80071adc4788383078e23cc1b382a705ee0b5c43b871504320f540c182b5097e12b42a88003107a2b242d580f908263c3a060cc35187a23c406082ca82930b8447788f116b62a140b48b6307f2029c5be8b99174a31c426b873b13de05240058451195624bc4798335190a2ff41168c35163e058c58682d9062223c4170814900160edc1d681630e2a24bc1e388ef029e23cc6ba822d06d223c417081490016269a188cb6f1406065c1258b77129223e400989d30f9630846858be9185228bc2c18c3d07ee0b2c6068c79191a153c51342e191e20b84477800b139d012e27e88ef11e2129c02584511c3d099e27e88f111de21dc253804b1c3e3e24155814f04cd0a8e15183bc8097175c2e68ce5049e012a162c8f91f3612ac0c4426791e221dc24c88ef045a0d9c3f4895519ca13fc127804b0c0e15cc2e680cd0af20c4413e82c483c721542de8846836723c443b831d04cd06be61a88f1081e18820d6c8f10ca1004e43b8853186e004a0c1c7e50e0a21dc61b85b10dd1004e7a5801282d30fe42be406f91ea1dbc1f640318062078c47a8759036623c2018c8f303c6) (ReplayFast.packedGroup 6 0x10947be83c3011e016426488f305b600e42128f7d0786023c25a81f3010a09547f8825b20122ef400d81ca80b300e400b8051084a3df41e1808f00b223c47f4803903850166478875900720252028c017010a109401c8089002e014402c806a811323cc0958fab072e0e640008039025d01ae01c812b0f8e021421288f10002022202cc051002e021421288a311e200046dd8fa9099e1a742ca81310241014600b803900fe0234000401780b223bc0288017084a096c26488ef096a23cc27e801b039a23c200dc03900d5005e02c88ef099228bc67c8c85150a0f4454c81bd07f201645cb851f0a322dec5d28a0316de23bc02884b516b6321c4cd8bab0072005c0958c6f161a1844663832103fa036c35c84fd084a2ef447880d917d216cc05b8c8d07e602645cf8c351bba19f423b886d13d22d343ad836d095e342c00d8c211dd23d3c2758b1117ae140410b405180b200e40b2805111e10596479812b02af3ea4000405180b223bc35784fd173e11e4375864911de1b7c2e8871500a21a8429684e280b300e402c812d84921acc2624059800200e402c8157025a04aa0abc69d09fa23cc3e388b307d20994187412d8b16215443785bd025a0e4c6a24059845a016425a859880b3016401c812b1f56134417786b306be093c08688f080b323cc01c88f1011a055c3298058821b13f438a85470c9a19241d4876f021904c62e58e7c811b133c34683af11e21c04284887d0f8e109401c83c70ba21c546ee85431dfa1b5c453831f02ca0e641c683b3051a0a44098808d1d0206820b2cddd084a0fec268415789fa08fa0a9c209074104f64368f390655036619f8a451e8e15ec247856701b23162096c59510aa16f40da85148217174417340df8822073480f8f0e80732bdc06f88f50072097483f80df01fb23d40f540df91e2037c01c88f120e2097206fc0e30fca1c5406f8411033a13f401c810b0e2a21b401c865303be20fc07e8eb4821727c4330906b0cd2193407ec5d7093d037e47980df11ea38b4261803908a9037e47980df11e21b8a06fc03904ba23cc0f388f080370b3c6f888430036091430b4039800200e406f40e5986a23c410186770ef1036e61a88f10d46061a069c145086e034a01cc8f11d7600e4237906b0cd221443f2886d0a3a13f424c86b70d820d2431584dd0a261b0c2b140d38b061dea01cc039208e23bc17888ef01b6092407e803987fe2014478805b17322a141fc8b0d09c2152c5d28c21186a3994478871510da039465580db11de08dc0d882db084a034c2c184370efe18440428ed51ebe05dc0bc803881a723bc0d88425184203940858f5f010a07ac11b82db17322a141fc8b0d09c2152c5d28c351cca23c438a886d1956147c6168335190a13f409e80d308123fdc33b8c71003640544b585530649034e06d88ef036231b43be405b801623d201cc8f10fca126425d8357064a1bd4199896b12ca2b3401c80d300b5042e0f58cab021623c40f380da821731c45cc8a8507f22c34270854b174a30d47328237066a321428f8c2d01b6331c1e88a99043e334c101840911de08d421281b1049233e451780990e46178425287251dd21a6c685854f025a18bc646815720f207e47b4844303e1039612e80db900a05b458f8165150a0fe40b4854b17322e943398237066a32144788715001623d43f288ef09fa098c3308c711fee2c3416c844f0472308461a8e65074a10dc655858307ee1554221842505b608d40d884bf07aa1bb437a849907a221bc67c8a2f1c3e02646ef87230bc212943928ee90d36342c2a78c8d0336092c04286ef01ca2ed4481815301a6036c566810a83372c3458f8b6f150a2a640cd8079016e17c40f6426391e208dc16d800b188500ce2b2803283db2ccc0f642578cc620c41e9423789fa08dc479823f8f8e1934478423791e208dc47987ad0afe1d6c6ef423791e219f4479421f8cb62dbc0de844108922e6425a8b1e83d3093c3578942838b0b446ef4187899a3f3c0f44157849206c40968423038a061c0ab8224830f067421189df05d2061a10dc57b05920afa10bccb11a42143a041c08311dd082629c84a30aad07f66158c4083d310cc5d34187830e23d20f3c19d08ee13f43f2871511de1984116859883cb2e9426b873a82a710840a9896b0dde179a0dac69d0369075e2848645094106f61618168836b185424385ee835f2ef429441a7950a2a641e884f283372dbc5428a9909da0bfa0c9ca8f1355061e5ba865c829302f4304414390fa34ba07bc42f03c903862c680e0810707a42e88083077503d61eb825681c3170426a40dd91de050c0c981d7049e10c2060c5670d69027621f84fb1a7e04da045c3290a51020e3228bde809f029c215404b811614a2019c4db04e50046294896b013900064788001006623d402588ef01ba05b4000804f0f8e004447888770e2a16c415a86870baa290a027c03311ea012c47781a5009e01661af9084809f00440c1804b006623d4478820901c1004647880110e2a0004009c7c703bd0046019804b150a33e41e888f111ea109447782ed0932069443b8463210a321461a83f916b6029c0b48b7d17322e945b18b6f16ee280c4cd8d8909ae1cec3d38e8918de1f2c3458b1f00260d7c54c8665071e3b7c61580c1082e31e42d98c8d009e00441ca863b0af2))) (q (q (ReplayFast.packedGroup 6 0x23bc00b88f5012600044778fe9000223bc00b88f5005a006c0028255033e309c0088cab02a2342c54283f91f522d6c0538b7b009e2e5c5d28b0514062dbc58684e1190e266c5d58c8500c231c447983351fee21f40cc833918420fd45f4858307ee005c6428c35000500b600d8039078e0004477850903ea0014042801b04aa01844798039028e0f1c00b88f5038200045ea803900362ef403088f312d60014042815104aa051c1e388ef024a21f4479896b002e23d400088ef0a1210bc1ef841d110e1c5c59a86d702f5004600d800504aa01844798039177a0d9c51f82f700ca006c002806100722ef41e3801711ea00041094005802e23d4000806111e6006c01c8bbd11de14243f2802d00c223cc000801b00722ef41e3836705ee15ec0088a5f024606ec0cf8c27049e1f9400088ef000a1af2008c03900362ef403088f306ce0bdc2bd82d70fca005c47a800111de1424281896b0a52104c48f8e490b5201f400882810772096c217842d1816226432186450f5a398c24a855b049e19bc5d9847b0bb900b61dc887d0e021abc24c8005005a316432186450af63b9c3488e53065e0c92016c7e511de14242f285e917aa103429983b48037005c47a800102ad0016217842d10fa3e543f284fd093202441c38dcd0b360c5a001c54d019500060b18051002e23d4035801b000200b402b897b0b4a21f401c8005052e1c5c24b820700d6006c0008051005a001438b801711ea065c5018cf920f2230c02b82851a560f446b186f51a1600e40018c7107ce32ac54283f916b6029c58684e116fa2ef419a8c851732071c5d281e51fee051403f8189019e1f9406b8fa501161eea002c03904a6021400b88f5045a065c2d288c300ae26c44178d630dea25ec0ac80030009015e6ba803901e100b602885a5002e23d4461801b00d6000443e8657093213f43f286b709ba0a7c1518671104a1b9c0168057007204a46a78657010e1adc00b88f5053215bc29181a30219015e292801711ea19042e680cc80a301ac19a8c85150a0fe400d8b5b009e029c58684e116fa280c5b78c8711f619cc00b800100720564028800318e23fdc22f80591a160f9c65581971b92094c03b9079177a25ac1e38cf9028a01fc284807b087609e403d803908be01641248d75032e21f41d68039177a005c02b407b8a12021401c845f0492065c1e38bbd02b23a8c05e82a1137207bc0408ea3017a1424042803908be016400b8249000635d41f388f5032e41e45de896b00f61e94062823d0072026a040cea3010a35d4124819700720b0203dc9b90542021443e82df0db20c2c03d407f803600e403583e71956000419a887d186a005c47a8c851732071c4cd87cb086e160c065854f01fd014600d800100ee2a141fc8b5b009e029c58684e116fa280c5b78c8711f619cc00b88f5032e01ac01c8335186a32140d384fd0fca04b46018451044e36240728cab08ca30846388cd30f9610dc2c183f71ed232342a7805080ef09240cb9079007201da028c039044e10ec22884470492065c1e38bbd002e032c685862f040217e41db8ece807b23d445282ef07e2061200dc039029e058c43e8499053e005c47a80510fca13f400d8061045a00e41e388a500d60bbc38a81850c1617e432683a90ade0fc42ea83db1ca61f3c3e08eb90a1a00f48318d5b03aa074c834830d12e62ef4140849d035a1aa4214401b802e08b40cb88f5114a01ac43e803908a20f9c27e84990fca04b414f801b1a7a093c1778715030a01fc14b8eb880ff20ec41e81ac80d723cc030c0170ca623d2001c8f500ba389c01c814f00fe000c163405d9a9600e202cc039039d014645e82d2803713f447a868d0c660dec5a440178072005c38389f511e200e400b844d11de112c23b4017833a23c402e8051003600e40dc805d00a2005c02c801b00d6016402e805100363fa4030406b8e3e00e415382ad054a172c7f488f3082235cc1a081410072044a030c8f308220b6c203841f081600e4477822102b202e41158b950462018447982db082200e407d405d91e200e400d8051002e01644798141025600e449786ab0b4a14241e38bbd11e60b6c208863d010a30c452f8887031e25ac82584730dea091c75d86d680b323c4028803900b23fa40a380171ff237745a689e90a121c5400d87c70dae21b40358b9f01120e5c1cc83b1075601740468155002e00e46ee85a91fd20f1c5de850900360202046c039064d022602c801702c1017601c805c80d7006c02882510072016400b822880b3006c497803880a3005c00d8039125e189c000401b80a2006c00b88f100720d440ac851d09fa1f9438a886d0182016442a84fd00721f1c1328259027a0e3436a405991e60b6c49c8059072e0e640a086850d4e08742bc85fb136231840ef405989fa1f94060834310da1c5428e83511902230c07086850b3a271435384530f7a250463085ac80a3005c00d806b11e214740288039071a13f43f2871510da3ce402c842f1176231c47987c7173e022438a87e509fa098437b858916161a84425852508b62134428848481130d7c3da406b8036005c0288d73082223cc3e388f110da1f9427e827700b210bc2e2868880b30304342859d0d5a0372028c8f11d7600e41e38bbd09fa194c6f5841b11e6297c06f401b8306005e01c801700a2) (ReplayFast.packedGroup 6 0x7c0028dff0042130479285d90722176c06340218476051c010811b1b5d008684b81ae803f23c400280310476006400f80211cd2104c03884111df623ca03fc17500db00ec84b803d04760f1c2d7814702e22dcc1dc806c809305fc024407d91e610540ee8295062501ee1b5855880f308bc2d7824900de1ec203bc8f50c7a3f547768e7080bb23cc20882db0625015e47a88991aca067c02ac42f1186096a024ca3502d501060208004805b0154683802c8083015475e802d805a01740d2807b00aa1134020824f0d5e1aca020c8f10e2e0a6c14b84990fca0244020402d80ae23c402a804900ee06942268007029e1c54016407791e2017424c805500ae08bc0d2844d053a0d3c0a7871500ee01e4256407b80ae01540d2844d0a36145c1f7405d80aa113447887e500ae069402e40798fca1834048851b13fd01de12786af0a150176117814908fd015e02488f1000e129c000404991e2015402b88f30092017422681a500ee001c008822280ef001c33a800080bb23c4003805708ee23ca024c8f100ae23cc0038477034a0154226804902ba057c51b8d9080930014478822f034a0154226850b13fe093c0568a3700ee15cc02e8715009101de0d28d9080bb04fc00240578256015602a88f1000e02ea02acaf70072004c47982b7079e215401d8375213209d4479823506ea004c09c40079d76001c002886f089e06940588c75107d012e47888770359001e00280b1089e23c43f28077000e0174478848f07ba0f64002831709f61b7200dc01300e60dac11786670aee01540254007800e23c4227800501620b8c02e8013213201fc67482a100e60dac36e84fb045e006c01d8576800f113c47982ed000a069403d83fd00ae001c08b805d0dba13ec3e3807d00f2154203fc2e300ee0ac447881ab09321b2a03cc8f3000a113c0d283fd029e01e203ec8f3099601f404f877480f300ec03c407b80ae001c002814f00ba113c058807b05da113c47988a30826347a03dc39900f6306c158407b91e6045c03b87c7183601ec51b407d8aca02cc3d5827280f723cc36e8ce7005e126c03c85510b461eac05940798c32062c1e483a680af0bb4003800511e6045c0d2807900ae23ca03cc82d0b3601e420988a31c2a10bc6df4079905a00140a7880b023a3f2202bc38d089e00140d283fd084e045c058807718ea03e441d88370dc2015a003c44f000a02c40038077849e1abc0ca4007800a017400386dd09f601ec03c80770a56063203cc07b000a01e423e85510b3621bc30788f080ef23cc3e382ed178a0694227845900ee0694227807c80ef28cc25b81150826228c03b86d480fb15843d6875b0eae13e429285a1028623c203dc49100ba159447884fd09cd001e0028013034a08bc02e85491eae047447887e5093201ec478887d09321f9449c86e71f2a1cb4003861d110613ba03dc07b09fa024203dcbc508fa15442cd81fa80bb090c02e40798bae16e42ff407781ee3852037c51b0a2e2522035c8f50c7a230c3ac8d6680cb043c099403180620012015c2b302b600aa030c70707dd01463728000807b004c477803d0c6223bc19185de807b0d8c009c013007a113c47a845111e2002c22788f508a2268c3b6876b151e0bbc81d403d8062014400985d111e21c5443b854306fe00f47a982a720e1015e47884990bed014600980b111e200f40d8871518ea424c602403d807a23cc5c08050807b23c401e88f50016004c47a80510c5a02c401882a707ce18e403781b280a3065c4788031093200f447a88a510ee004c0588c7503d2180c2d3805111e2004c058803d11ea18cc849800a80a301446058e8080a302c447888f518ea21dc38a800b0a86272a01ec03d033e17ca01ec03111ea004c05885ed1db607a42f988f110ee18d431b8607147a13da00dc56d0bd1004e018801b0ba221bc47887150a86004c8358633066e00c400d85d111e241ac4378715207e150c05188f306ea03a40df801b8062004c177803d11e21c54119816d001611340a7801b002623c40b6800b1d7a00f200dc1b121260894127801a807b004c17788f107aa1bb401e84890a7e1932024c8f10fca126410a84bb0dce1224478873300920132009c03110de004c2e886af0a2e23d4478821902161f941cf84c703621722027c03b04661abc43785d102ce1a5408e85fd0316154478f8752802705b401888f5009e004c4028303007608cc437837511e20f5438a87e509321bb425f8051102e2064309858f0cd2387c2378ddf079e21442eb85cd0a22356c0b3860b0c9a040408e8079029634c421485f104ae0a0415d405191e200c4027801300a20f5437687e50e2a2e644028b0d06e223d41818a990a72147c58f815316f62e9439d8c350da633e44378335190a32ac68580570b1e377c61085111cca19846388ff7074a034a02bc01311ea15d2028c03100a2015a02cc4fd0c9214dc326405789fa1adc47883d50e2a1f9420083830c92010429b84a90d0d014601888f50466028c4788877056a03aa009c8f111e61c5400940118e2a0042027c8f5009e0e5c1cc844d076606942da404f91ea113406188f111ea113447981b12126047c2ae402d8fca27142e184e517b5006e47887e510ee146c2e185d50359005e3f286f08023146c38d400582da000600088f0800734ec4aa40018002)) (q (ReplayFast.packedGroup 6 0x19e40004021800e0082014c00711e61d6428d80218a8e23c200fc00d034a0184054802c801b092c478801d042223cc3758087001a010200ec007040a083c108824f0e0e007400387590fc2145c5a58e8e803b000430481d710de228c2e885170eb200746d783c7023a013c756835d086a20ec6a2401d90de174428b8855091a3a340fb8702800723bc11780028033005c4e58004802f007c357851711e21e64010801f003223c43578517002e192422c801c80431c5447884990fca15042f384b10099007e002801f1f8623d200fc01f0042228c01a4021800a0a9c479836b0042112c1718c1e804323cc16b837f11e60014052823b06d601cc84d8021005e0bec6b24021800a39d401080a5005200ac3ac888f110a23cc1b5807306fe08ec84d82fa805723d40028fc3004100a60108029000a008473a82a70eb223cc1b58c1f08a201da014c01f11e90086010805f0f5a1ebc3d580190d5e00a43b78c25009500a601486af0f5e39d447a800708962cd42418a43188623ca014c0190d5e00a423a84d311e100a6002802100be00a447a803d0896067c1538031000a008402f802911ea39d42b7802a80631494521858111e60dac84c853b00e60174055831b0c7100a635787ad0f5e1eac3b7864313ae136424985310ab50086010803106fe0014052802911ea08ec6a5803511e60dac16b807321360bec03b80290062359201ac005183600d4611823b014a23d415387591aca0c0431e86430c8a01140844035800a23d415382eb006a1d646b2804300ea01cc09d8045822e001201ac03505d6001413d40438eb21604002823b014a0a9c32186451a4e275c6c38c25050e0dcc3ac800506fe0d143ac82eb000a0d3201acd4b11ea067c1808076806300140148306805f0014183402b8896306c0e84029800a0a9c2258f4500431bac478401f800a3f0a00ec6af10ee17440214019854e001460d800500320464264865e803300141b78005003a045c00c88f50896015c11d81470052007c12786ad189603d40ce8425072e28dc5a68c2708da096c055802f005614a41b0909702fe0f1c0b8840510ae0d6200fc8f100ae006447a844b00422d3401480050a2e08ec0a387e50062006478e801d173e23d4225800500ae307c3f28517006a00143ce829d053200745cf823b028e007c09a4035806a006478e801d173e145c47a844b00ae001424d848f092a0a2c0738a3712a221b4217859c806b13a4105860d052e15bc51b895110da10bc2ce84670b0d00c662580f5084a347c1cb8a37015600bc1458361093605fc2308c5903e6072451a817080530f1474c40218032067447a401f823a36ba00ec8f3025600660188005003223cc3ac801d08260c0400f811b214a01fa00fc029000a00644798759003a104c1808f2304b6045c2d78517003e001400c88f30089007e294801f11e211a403683590bd6178c50f8241008d007e5b9823b028e00d200ec01911e61d6401480050b5e045c451801d023a046c1ac8301008a145c47988a3101620a41e387591e4600c411d8e6904b616140c08bc500d602cc47885e310ba1efc13580a108b900760028031047600744a7807f03b1007648c86cd033e38b200cc057000a01cc1b58071003210540444019800a007c0c0801d003223c410680f5010202147f4806a803f23c4038801f00ae00c40108005047601cc106836b00f6293403e896b1c920a0402a86430c8a398c024800506d600c4039823b149a25ac7248c1b02323602024cee10092097c379404981ea0014018823b028e078403681f3087e012202ac07100ae00141b5803100e608ec03d8a4d051e23c45c78bb100aa1dbc3b8852905ca425a044c331062502160c0823b078228d41228e85020902061b58379065a041c1c5407b800a16bc1dc40778d5e2cd422240718062001407a82690b5e01dc038820d000a0dac0398ef707720f1c10d830903b500d601a806a80ef0014022d09700e100a60188ff9000a01144798073082208ec22580211f560e5c0144045808a00147fc88f306d6015c1e382f711e601cc31e88c3171e01dc6da8b8700d708ec0a38a5f0d8d011631e88c31ace1dbc3b885908043015c00282b3015e0114015828b0936124428b806b000e0084274853505e90086002803104760674212825b0116008484b86fd00d901ae00280450a2e0acc1458491093623c4057802f0ade00c411d8147010a0014057802b00ae046c040806b118618f44798b8f00e601ea040c0050b5e0ee408d800511e202bc015856f00ae007c11d808906960d4c046817508d223cc764825f0101023684b8080811303d401880050b5e046c159849111e202bc015802f0ade015c11d814706ca020484b817508d21c14479836b041a0be44b582cd02fe180404e864b080a0a0436d4085810a145c14584910936230c31e84e90632022447940858b5e01b423488f300e60dac38780c9010a027409b841301a2157c0b786431816021c0b98f7e811723cc1b5826e81130dac042c0af005e08ec03986fa810300c42948e6900aa096c2098c0b0506226202bc005006208ec73a835b05da0b5c47a88f30b5e020401588f10a2e115c84b83b900da046c73485290826015a040c2ed11ea0b5c47980050eaa0464036807188d223c2010cebb1c85007e00f819d033e3a7a00fc8f10e2a) (ReplayFast.packedGroup 5 0x180121244002800711e6000c75d800111de065c117800b00f2252412784fd000a341c477819701aa0c142e9804a8017001475d800111de146c05887b0800f001400088ef1d76004c0018007001600541ba886f029a049c384400b800a004c0018007000223bc0cb822f1292093c683800b00223aec00680158026002c0088192801b003443789408027002400c88f11d761f943dd400d800a000c479800700e608bc1ba812700761c2437d84fd0319000628480010019004600080168017000400a40039f960006005800900060004479400b8016002600880071b9603f2000c8f100a6004c029800111e221b45cf800908ed004e02d8011807223c401180e2801308ec47888ef032e00440118cfd096638b47e5860b049e02fa003c3ff11e6001c478800905ae0072004c8f1000e007401c801f047623cc1ba8073004a01f416e88f1002600ec0048007005100264778d3d0d62008401b824d10ee078c00d8027020600ac004401d8e2a0074478871510ee016c24c81c4803700e419d840500c6006a004c009080900960038197004900ae1e583cc8027001c4798013004b00a44774007803e23cc2088039047601cc0ce8d5711e200e400f81b711e6104416e807306ea009400f8039213208ec003907111de28ec4db824f00b1001e838800680531424006402791e609fc13881908047019c020400d91e2008c02d80190046000401386ff0a6e0032013c02300023c0c7f4812710da1c547c5803b01e6009c38a801901d9009e479802711e6007c03440238e2a025c00c9070802302c40084021845e15da009c0131705001e00388ee803701cc117836b0aee00fc00482ab097216f42eb8b60801308bc039801300ca0dac2bb866704da0024149801b082a10f2009c0130009007e01e80048007000c095401d875223d200bc76f11e900563b888f48017001c00b88ee8007000c27e88f10e2a002c00184fd11e2001c041400b8f0e002a001c0190b96000c00a8771111e19b200ac01f000623bc47885090b9603bc00087a902fa007c00188ef0a12172c0778001022100363578648800701040068023016a109400f800300021f8446084fd034a00cc0ff80510cfe159c12785b7202e1e4c72b400d8006001c00087e109fa119447981a90081000e3838015072e0e6451d80671a76000c0068d04802b008401488f3003a0054020401d80ce1c1c69d801d000500a63838faa80431c1c7d58028803f23c41c68707033a0d044798019003e23bc3ac871509c9007e00f8eba803b0074682401f8eb2007c4c78020803f001c015822f034a035400f806e8057))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 7, ReplayFast.get4 done.1 0] = [0x40008a4080000000000800060000000000000100080600000a0200000000000, 0x40008a40800000000008000a0000000000000100080600000a0200000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x40008a4080000000000800060000000000000100080600000a0200000000000, 0x40008a40800000000008000a0000000000000100080600000a0200000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 7
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a4080000000000800060000000000000100080600000a0200000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x40008a4080000000000800060000000000000100080600000a0200000000000 (by simp)
  refine peel_all [45, 53, 55, 77, 78, 87, 100, 157, 158, 175, 219, 226, 229, 231, 235, 250] 0x40008a4080000000000800060000000000000100080600000a0200000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j8.mp hpred)

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a40800000000008000a0000000000000100080600000a0200000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x40008a40800000000008000a0000000000000100080600000a0200000000000 (by simp)
  refine peel_all [45, 53, 55, 77, 78, 87, 100, 157, 159, 175, 219, 226, 229, 231, 235, 250] 0x40008a40800000000008000a0000000000000100080600000a0200000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j8.mp hpred)

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 (by simp only [e0, iff_true, iff_false])
