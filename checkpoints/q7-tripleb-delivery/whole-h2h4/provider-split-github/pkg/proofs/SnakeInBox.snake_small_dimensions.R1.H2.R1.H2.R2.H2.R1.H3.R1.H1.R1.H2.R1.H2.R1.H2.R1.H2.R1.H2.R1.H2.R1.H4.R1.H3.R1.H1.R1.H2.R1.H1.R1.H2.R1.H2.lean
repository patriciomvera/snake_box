import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a233c4784f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x14e29451883) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x2023846e8d1)) (.fork (leaf 0x15e27c4780f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb6565234)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ee35c698c7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17627c4d88b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd5da4346)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe21bc35867) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2102202402803004)) (.fork (leaf 0x1d22c454889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16e2644b893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc6d8623e)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b634c6585b)) (.fork (leaf 0x18624c41803) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822c4578a9) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x146685508))) (.fork (.fork (leaf 0x10c15f) (leaf 0xe2dbe24e)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d61b43582b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x20238460881)) (.fork (leaf 0x1ca2b452825) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1da3a4728c5)) (.fork (leaf 0x16625449883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbf57723a)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c23646b859)) (.fork (leaf 0x1021e43b875) (leaf 0x10de14426))) (.fork (.fork (leaf 0xce12423843) (leaf 0xee1cc33863)) (.fork (leaf 0x1de2bc5382f) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xdcdb2362)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021c43786d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d62ec578ab) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1d638c6586b)) (.fork (leaf 0x1b22644a889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xce595242)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c237c6d89f)) (.fork (leaf 0x15a2444688b) (leaf 0x13783e))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x1ee3cc6b8d3)) (leaf 0x3603c0600b115c2a048030))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23dc798b7)) (.fork (leaf 0x14227c4e899) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xe7dc8250)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 15 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d21e434867) (leaf 0x12c828))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e63ac718a3)) (.fork (leaf 0x16224447889) (leaf 0x125643274))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xba56d236)) (leaf 0x1722dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xea1cc2a835) (leaf 0x133836))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xde19c27847)) (.fork (leaf 0x17e2c45782f) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xd9dac248)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x14620c11803)) (.fork (leaf 0x1762b4558a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xca58d240)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1c23746d89d)) (.fork (leaf 0x11e23445883) (leaf 0x13683c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1822c4568a9) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1288a0)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e234467851)) (.fork (leaf 0xe21b43582d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x5702e)) (.fork (leaf 0x15229c52889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc357f23c)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1f23646a899)) (.fork (leaf 0x1021fc3783f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ba2744681d) (leaf 0x144681286))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xdfdb836e)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61d439863) (leaf 0x105e04262))) (.fork (.fork (leaf 0x10b13f) (leaf 0xea1541a815)) (.fork (leaf 0x1da2c45682d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1b627c4e89b) (leaf 0x140850))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xd259d338)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19e2444788b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xb255d2b8)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1822844f891) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xd219c23827) (leaf 0xeb5cf252)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 13 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19e32c4784f)) (.fork (leaf 0xe21a433829) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1c629c51883) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d6394718a3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x12363f272))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb8569236)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1622bc5388f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xd7da8248)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b635c698c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762bc568ab) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xea15429845) (leaf 0xc8589310)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19224444809) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1822c457831) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13e26c4781f) (leaf 0x148689288))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xe3dc037e)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x102139) (leaf 0x87)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da394628a5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13c848))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23646b859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1348b8))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xdedb624c)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b23544a855)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xde13c1780f)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1d632c5586b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x122894)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1f63cc758e3)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14227c4e821) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xe95cb252)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 13 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1de33c4784f)) (.fork (leaf 0x10a169) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16a2b4548a5) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d2394718a5)) (.fork (leaf 0x16228448889) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbd5732e4)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21dc39867) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x2023c4778b1)) (.fork (leaf 0x17a2744d81d) (leaf 0x142854))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdbdb035e)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1e636c69893)) (.fork (leaf 0x1de1bc3382f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x15222414809)) (.fork (leaf 0x1d62b45588b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1722644b889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x121812)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1c23746a89d)) (.fork (leaf 0x19623c45883) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x1822c456831) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1458da))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xe6dc6250)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1da1b43584d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x6a054)) (.fork (leaf 0x1622a452889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc4d82302)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f63746d85b)) (.fork (leaf 0x12622c41803) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822c4578ad) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x145683504))) (.fork (.fork (leaf 0x10615f) (leaf 0xe0dba372)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e61cc31853) (leaf 0x107607262))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x7a0d416825)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1b62744d88b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xd45a1246)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x15e27c4788b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb4561234)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1422744c821) (leaf 0x15069928c))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xed5d3254)) (leaf 0x1a233c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(prev h 13 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be33c6588f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1c629451883) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x11b806)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1622b41882d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x124818)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21bc3382f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2402803004003004)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1d239464869)) (.fork (leaf 0x16e27c4c897) (leaf 0x13e84c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc758730c)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1b634c4d85b)) (.fork (leaf 0x13224444809) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1622bc54831) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1be2844f81f) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xe35bf24e)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x85)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d2394628a5)) (.fork (leaf 0x1a626c49883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc05792f0)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b235c64859)) (.fork (leaf 0x102a03) (leaf 0x10e615428))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023e440879)) (.fork (leaf 0x1de2fc5782f) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1f63d479873)) (.fork (leaf 0x1ba2f45089d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x12681c)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021c437831) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1b22844c889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xcf597242)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c237c6b89f)) (.fork (leaf 0x15a2744888d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1da3ac728e3)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1822844f89d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x129822)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 13 0 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d21a433829) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x14224446889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xbc5712e0)) (leaf 0x1ee2e45b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21d42a835) (leaf 0x10c611266))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xba16c2684b)) (.fork (leaf 0x1622bc4782f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de33c5786f)) (.fork (leaf 0x13a26c4681d) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xdb5af24a)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e635c69853)) (.fork (leaf 0xde19c2782f) (leaf 0x130830))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x12222408809)) (.fork (leaf 0x1762b45588b) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x13225c4a889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xcb58f240)) (leaf 0x1f62f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19623445883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1be35c678c7)) (.fork (leaf 0x1622b454831) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe65c5250)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1b43582d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x6604c)) (.fork (leaf 0x1722a453889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16a2744c895) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc3d802fe)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1be3746d85b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e638c59873)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x144e82502))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xe05b9370)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61dc39853) (leaf 0x106605262))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1422741081d)) (.fork (leaf 0x17a2b44682d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b62744d893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x123816)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be35c6789f)) (.fork (leaf 0x19e27c4888f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb355f2bc)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c48821) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x12a8a4)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 13 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1de33c6388f)) (.fork (leaf 0xf21a433849) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023f47d8dd)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e6394718a3)) (.fork (leaf 0x12223c46889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb956b236)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf21d439835) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x20230440841)) (.fork (leaf 0x1622bc5382f) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23bc678af)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13de74282))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xd8daa248)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b635c69893)) (.fork (leaf 0x1de1bc35867) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11620c05803)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x120890)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19226444809) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1622bc48831) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1be27c4b81f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x10218428821) (leaf 0xe45c1380)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 2 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c234467851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x4f01e)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16a2744a893) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe214426849) (leaf 0x11e88c)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1c23646a899)) (.fork (leaf 0x1021fc3b85f) (leaf 0x110619268))) (.fork (.fork (leaf 0xa212423809) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17a2744a81d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xdf5b736c)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1318b2))) (.fork (.fork (leaf 0x10413f) (leaf 0xba1540e815)) (.fork (leaf 0x15a2ac5282d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13e2744d88b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xd159b244)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13e2444788b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xda17426845) (leaf 0xb155b2b4)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1c22844f899) (leaf 0x14685c))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xea5cd252)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 13 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xda1ac3182b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023e460881)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1a22c448889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11d80a)) (leaf 0x17e2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1ee1dc39867) (leaf 0x10d613424))) (.fork (.fork (leaf 0x107145) (leaf 0xea1cc2a853)) (.fork (leaf 0x1de2bc5388f) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x2023c4688b1)) (.fork (leaf 0x1422744a88d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdc5b1360)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1aa34c62895)) (.fork (leaf 0x108a0f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1422644a889) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcd593242)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11862926c))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1622b448831) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe75c7250)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1b42682d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x73066)) (.fork (leaf 0x1d22a452889) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e23a472869)) (.fork (leaf 0x1aa2744a815) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x11f88e)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be36c6585b)) (.fork (leaf 0x18622c41803) (leaf 0x1358ba))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x145e84506))) (.fork (.fork (leaf 0x10915f) (leaf 0x12789e)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1e61cc29833) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xde19c17827)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x17627c4d893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xd55a3246)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19e2bc4788b) (leaf 0x139842))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb5563234)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x14227448821) (leaf 0x14785e))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xee5d5254)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 17 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19e32c6388f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12b826))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f63cc758db)) (.fork (leaf 0x16629451883) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x2023846e8a1)) (.fork (leaf 0x19e27c4780f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xb6d66234)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ae34c63897)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7e0ec1782b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd65a5348)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b635469893)) (.fork (leaf 0xe21bc3384f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x610a212422843084)) (.fork (leaf 0x1d22e454889) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23a472869)) (.fork (leaf 0x1ae2644b893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc758723e)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f636c6985b)) (.fork (leaf 0x18628c41803) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1622bc568ab)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14227c4d897) (leaf 0x144858))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xe2dbe37a)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d61bc35863) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x16626c49883) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbfd782ee)) (leaf 0x1ee2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021e42c839) (leaf 0x10e615266))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023c440871)) (.fork (leaf 0x17e2bc4782f) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1422744681d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xdd5b324a)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021c437851) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xda1341680d)) (.fork (leaf 0x1d62bc5588b) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1722844c889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xced96242)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x15a2744688b) (leaf 0x1378be))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1f63cc6d8d3)) (leaf 0x1171b1))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x14227c4e891) (leaf 0x14c691520))) (.fork (.fork (leaf 0x10a163) (leaf 0xe7dc838e)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(bitC h 23 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1de37c6788f)) (.fork (leaf 0x1d21a433849) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16a2b4528a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e63ac71863)) (.fork (leaf 0x1a224447889) (leaf 0x125643484))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbbd702de)) (leaf 0x1722dc59897)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ea1d439835) (leaf 0x1338b6))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xa213c2684b)) (.fork (leaf 0x1de2c45788f) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12581a)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x18620c21803)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcad8e240)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13623445883) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe5dc4250)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1b43584d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x5b036)) (.fork (leaf 0x1622a453889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa25449815) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc357f2fc)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1b23544c859)) (.fork (leaf 0x1021fc2f83f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ba3544e895)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e638c69873)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xe05b924c)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61d439853) (leaf 0x105e04406))) (.fork (.fork (leaf 0x10ca17) (leaf 0x13e25c0f817)) (.fork (leaf 0x17a2b45282d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1762744d893) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15e27c4888f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb2d5e2ba)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1c22844f891) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x12a824)) (leaf 0x1a233c658c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 13 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d21c434867) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x110a1f)) (.fork (leaf 0x1c62cc51883) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e6394718c3)) (.fork (leaf 0x11018f) (leaf 0x13a844))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xb8d6a236)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xf21d439855) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xea1cc1a833)) (.fork (leaf 0x1de2c4578a7) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23bc758af)) (.fork (leaf 0x1422744d81d) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xd85a9248)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xde1ac3382f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e2b45588b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1181e9)) (.fork (leaf 0x16e27c4b893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x120810)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x15226444809) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1e22c457891) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x148689510))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xe45c124e)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1a233c64851)) (.fork (leaf 0x1d61ac2582b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x105139) (leaf 0x4e01c)) (.fork (leaf 0x16e2bc53827) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2644a893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11e80c)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021fc3b86f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13a2544681d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xdf5b724c)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xee1d439853) (leaf 0x131832))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x7a0d40e815)) (.fork (leaf 0x17a2c4568ab) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13e2744d893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd0d9a244)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x10f18d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xb0d5a2b2)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1822844f899) (leaf 0x14d693524))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xe9dcc252)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 13 4 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 9 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea394718a5)) (.fork (leaf 0x1a228448889) (leaf 0x13b846))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbdd742e6)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1dc39867) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xba16c2a853)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xdc5b124a)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ba354698c5)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x19222424809)) (.fork (leaf 0x1762bc558a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1b22644b889) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x121892)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19626c45883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1e22c456891) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xe6dc638a)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ae35469893)) (.fork (leaf 0xe21b42682d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x72064)) (.fork (leaf 0x1722a452889) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x11f80e)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x14622c41803) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622bc56891) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x145e84286))) (.fork (.fork (leaf 0x10815f) (leaf 0x12781e)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61cc31833) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd4da2246)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1be35c4f85f)) (.fork (leaf 0x19e27c4788b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb4d62234)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1822844e891) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xeddd4254)) (leaf 0x1a233c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(pinD h 14 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1de33c6584f)) (.fork (leaf 0xe21a433849) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15629c51883) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d6394718c3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xb7d68236)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622bc558a7) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1da3945686d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x141852))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x124898)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e635469893)) (.fork (leaf 0xfe1bc35867) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x640a813024043084)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239454869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xc7d8830e)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1f636c6585b)) (.fork (leaf 0x15224444809) (leaf 0x114621440))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1822c457891) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1be27c4d88f) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xe35bf37c)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1a62cc49883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f23646b899)) (.fork (leaf 0x104a07) (leaf 0x134838))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17a2844e81d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x12689c)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b235462895)) (.fork (leaf 0x1021c428831) (leaf 0x103e00260))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1b22e44c889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x122814)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c237c6789f)) (.fork (leaf 0x15a2744680d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ea3cc728e3)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1c22844f89d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x1298a2)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be33c4784f)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1d2394718c5)) (.fork (leaf 0x16224446889) (leaf 0x126645274))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xbcd722e2)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1d42a835) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xbe16c2784b)) (.fork (leaf 0x1de2c45782f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdbdb024a)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e636c698c3)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1322240c809)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1422644b889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xcbd9031e)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15623c45883) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1822c456891) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe65c5388)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ae354698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x6704e)) (.fork (leaf 0x1d22a453889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2744c895) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc4581300)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba36c6585b)) (.fork (leaf 0x20220430841) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622bc568a9) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e634c59873)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x145683286))) (.fork (.fork (leaf 0x10115f) (leaf 0xe0dba24c)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61dc39833) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x14227c1081f)) (.fork (leaf 0x1da2f45682d) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1762744d88b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x123896)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be35c6785f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11a804)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1c22844f821) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0xecdd2254)) (leaf 0x1de344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(inc h 13 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(inc h 17 3 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1de33c6384f)) (.fork (leaf 0xf21a433829) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023f4768bd)) (.fork (leaf 0x15a2a4528a3) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e63ac718c3)) (.fork (leaf 0x14224447889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb9d6c236)) (leaf 0x17e2e45b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfa1d439835) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xba15426845)) (.fork (leaf 0x1de2fc588af) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x17a2744d895) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xd95ab248)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1b635c69853)) (.fork (leaf 0xde1ac2782f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x12620c09803)) (.fork (leaf 0x15e2b45582b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb215422815) (leaf 0xc9d8c240)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1922a444809) (leaf 0x115623444))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e22c457831) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1be27c4781f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x128820)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e234467891)) (.fork (leaf 0xe21b43584d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x5602c)) (.fork (leaf 0x1101a7) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2744a893) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc2d7e23c)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b235464859)) (.fork (leaf 0x1021fc3785f) (leaf 0x110619430))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f63cc69873)) (.fork (leaf 0x17a2744681d) (leaf 0x143856))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xdfdb824c)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xea1cc31853) (leaf 0x105603262))) (.fork (.fork (leaf 0x10613f) (leaf 0x13a2540e815)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17627c4e89b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x102159) (leaf 0xd1d9c244)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1be36c6789f)) (.fork (leaf 0x15e2444788b) (leaf 0x138840))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xb1d5c2b6)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x2023e47b8e9)) (.fork (leaf 0x14227c4c821) (leaf 0x1468dc))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xeadce252)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 13 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d61b43584b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023c460881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x340580a012223846010) (leaf 0x128649276))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11d88a)) (leaf 0x1ee2fc5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c23646b899)) (.fork (leaf 0x106a0b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x109145) (leaf 0x20238440861)) (.fork (leaf 0x15e29c4782f) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1422744a81d) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xdcdb224a)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x10c16f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xba1340e80d)) (.fork (leaf 0x1762bc5588b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1722644a889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xcdd94242)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x13a2444688b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1e22c456831) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe75c738c)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1da1b42682d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x79072)) (.fork (leaf 0x1722c454889) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc658523e)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f637c6d85b)) (.fork (leaf 0x14624c41803) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1da394568a5)) (.fork (leaf 0x1622bc56831) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x146685286))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe25bd24e)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ee3646b897)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x620bc1682b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b627c4d893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd5da4246)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023846e8d9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb5d64234)) (leaf 0x16e2cc51833))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1c22844e821) (leaf 0x1478de))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xee5d53a8)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25c4574896e88031ae435e8a4a87ff3ab412c8eae87db0fb451643fd8e0a1c0c0e543c990a60f221f8c9fd14310fb62e98abb0ba90f9e0ad81ee879f1c0437e81ca879b1f240e543cb8c9a25da1e4c851039506de0db8a30878f28cc3988acf0e510f163c383c383ba08da1d9c15903dd0ec63e4881a86530ca451c43a190ae072a1cdc6fb147d0de62a98a3286ef098411f42c185820aec0e44089811214fc51c4375889611343544373910a06d44454369946627a439343658492077411d41b1836228c21b1ca3f13822b8c4de43619456021412480ba86bf27b4519434d912a0d321a8c39306fa0d3e1a1834503910ca61948871069b22640f7434b81ca039c0eb432b906e20ec0e54329947221b40dc8870864f0cec19b81c8864b28ac1ce832380f602da18cc62914650c5e16382ac862b28ac1ce8089016d0c4e1a0833f03910c4618d832103ad0c3e7678ede85470a8c684430d8546341a181c2a31a090c061518d0285e30a8c680426f84de3072177c26f18350bb61378c1885d709bc60b42e984de305213dc27b181d0b9e13d8c0c85cb09ec60542e384f63022170c27b180d09fe13f8bf085bb09fc5f742d384fe2fb2168c27f17d50b3e13f8be8858b002c5f0429185222e3a15cc29117190ade1488b8a856b0a445c4427d84fa2dba142c28516bd0ace1428b5c850f0a1c5a84279850e2d3a13acb4104ea09e459942b184ea2cba14dca2305350abe3e18a3a855b0e341be42ab94621acc55886b0855317c42f98a4a80a7014c02680510ba61e6c51842a399fa000467f41ad835a28c214fc07b00e50a66487891103950a26501896a85072d9c5b4808b8a7a022c51c427f97ca07ec5f3427b98063014095c12b0c5628ca095ca31025628f213bcbf314f62fd20aacc1f18420552137cc110456304a136cbd1179e2e9453a8ba680172e4c005828b05222f2c1368b7f171e2e7c005829104fa2f2c1368bcd17662ed45d28ba717362e3414c8b7c84db2ef45dd8b7514e62dda005c29f05460a445c8828b17060a245b9828516ca0a0c137827704f609fc136800b1dba3b6c57a400b80162c0a136c26d162109fe13f8b1a84f709ec594427784ee2ce2137c26f16910a0e1418b5685472e4c5d1429f85220a2c13e8bb717722e945d38b93173e2e3c5c0829996de2d9c5378b6884eb09d458e81f3163d09d613a8b2085232e141008b86851709f41448b7084fb0a2c148827d04f209d45a18b45167a2cc45998b2d1642043c58f4291850e2d4a145c28516c10a26144828705062d52144c28516c50a1e5a5800316990a165ac81f916b50a0e137827d168d09be13b826f166d09de13d8277164d09ee13f827b163109fe13f82831db63b64579428380162c0213fc26d161d09f61378279166909be13b826f164909de13d8277162d09ee13d827d1db23b5c578427d80162bfa13dc26d161909e61378275164509be13b826f162909de13b82791dae3b54577427980162bf213bc26d161509d61378b1304ea09dc7698ed115d509de0058af884eb09b4583426f84de09d476a8ed315d909d60058afa84df2c24136ca271609002e5118af680130024554800a84b70024553800a84b30024552800a84a30024551800a845b002454f800a800f0024546800a800b001452d80068457001452c80068403001452b80068007001452a800680030004529800283f70004528800283f30004527800283e70004526800283df28a45128a4683af289c5118a44839728945148a428393288c5138a40838f1f6c00341c58fb2001a0dcc7d7000d06d63e9800683331f4400341978f6a000a0c3c7af0005061632180068307190400341818c7e001a0bfc63d000d05f631d800682ef18e400341738c6e001a0b7c635000d05b6319800682d718c400341698c12000a0b0c6070005056e2b3800682b3159400341578ac6001a09fc55d000d04f62ad80068277156400341398aae001a09bc555000d04d629380028267147400341318a36001a097c519000d04b628b8006824f145400341238a26001a090c511000d047e2878006822b1434003411189a6000a087c4d10005043600384cf0009042e00384cd0009042600384cb0009041e00384c90009041600384c70009040e00384c50009040600184c3000103fe00184c1000103d600184bf000103ce00184bd0001038e00184bb0001038600184b90001037e259800881b712c400440d9895e002206ac4ad001102d625580088167128c00440b189420022057c467001102b623280088157118c00440a788c20022052c3cd0011028e1e5800881430f24004409f878e002204ec3c30011026e15a800481330ac40024097855e0012049c28900010236142800080ef0a0c000407584f20022038c13b000901be09b800480db04d4002406982160002033c10900010196083800080c7029c0024061814a001202fc0a300090176050800480b7027c0024059813a0012024c09b0009011e04c80048087025c002403f80e20002017c069000900ae033800480530194002402780be0012012c05d0009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xc34168851519d50b462828cf8856b0c0c15a851519d10ad62828cf685670c04159851519cd0ace2828cf485630ac4176828717f60b92158c155184d0a0e14182eb05c60b445fc428382aa309213cc2b509ca0a0c15982790562141a295cdef072a37b2266c50907be072c27d84cc88e3225c4498471069914a60a984dc892f07e4295852880e707e403c8072875f172c1d784968b9722d41c0443983e613321f8c1fb0871013e0258a31009e264c354400980120fc22e4c1f9081110362068a2c84d7099c13545c7846e2a0c11d418f831a29e40c74485890a28fa054c201015117163568a308b871acc51845bf890a28fa23fc47f147d0fee1fd8a3c8b7b1cbc51945bb8e5628ca2dcc72d146516de3948a328b6b1abc51845b38d6228c21aac355147116be00087ba8b5b09444cf45a5925e28ea12cc25913e912a600287e084b7096c25440bb817628aa2b4c2010ad1166e4378a38811f0de4513808e851b0004146459990e228e228fc0030a3d044e0fd811286a70d4c51c435786ae28e21acc35914710d761ae8a3886b70d6c51c4597845619122cac1f900e502fe05f8a2a816f02dc51540b9817228aa05ec0bd14550bd617a8a348b2707cc01641b3836628c2179c2f314690506115814088d3094423441af835e28c2035c00300d50a060fd860c800f001c14042fd85fa28d217dc2fb14690bde17b8a348b2324cc51d458f926a28ea2c6c25b1425159e4de8a3e8acb270451f4563801228622b0c9b9147d157e4958a3a8abb270c51f455b937e28fa2acc9bb147d12062408a3e8aaf1764516455583f214a22a9c5dd1459150e2e98a2c8a7f176c51644b58baa28b2169c5d714590ade00484b4850f0b4c15b8bd917b62f445e7826d0a7e0adc5ec826d179e2f445ed85e9177a2f045d58b93050d14fe51580ed17762f045d58b93050d0ade15b853f0a860adc5c98287175a2e5415a84e505060acc13c850705622cac5308b2c8a870adc5d38bab17260a1a29fcba517562e4c143453d9b8611846e2453598aa1afc62b4533945603ac05c45078a0e2cfa249c4931d45149e2498ea0856f0adc5e3428385062daa272c4e516f100be51a803b005e0bda292c2c70596264c4b5452383b61362290c393146913660fc833b09b11476653873d1951146e6e1889b1b89146665387431951025e51a82f5012e0bda28bc6cd03aa07bc00281d68a2b338c1338ce08a071c9c51942f985f228d202bc0570a0628b2289c97f09a514460948a330f2628c2287c381152a0dea286c99307be25aa285c8971126292a1b4ca330aa20da2284c6530cb2072a133c26714661e8451644dd849a08da20cc24d046e0eae0f381e503910d9e1d483ab145a0b162a885d28517106451f427f82a608da13ec367113628e213dc6670cd2072a13bc1f309b909be331865d0395002e13b850904de09ec1428c0104fe002c5c9827d17360b141368bae80170b14136828b17662f240058be28a1305546154277987e30f42848277185d14261428bfd05ce0bbc16ec15518510a1616e8509056e2f24142828b176914265ef82b7178a2eec5de8bdd17a229dc5e742b7850a2ec45c9828784ea2e5a142c27504fa2e7213ac2b70a12142c14282870a0e09d2285c28316d914262728b7a8a0f141c5168b3b0a062cf2283cb3b00ae2cf2282ccef000e33c2280cd29000a34aa276ca351a6e0b2c69c44eb89d628b46fe83af1bfd13ae6fe88fb1bfd13a651a8e73087e39d2249ca3b1d3e124c74e42b99d7e096c76042919d8e0024764428b84fa2e8414884e505162dfa13ec2b909d20a0c13e44e989ca2df2141cb67050628ac0438b6889cf346c3e68d1c844b329c1128ca889cb2dd41bc8b7689c32f3c5e885fd0bf207ba26dcd6b1afe36046b88d731aca2a646ad44d980fa01ca26bc1ef0402075a26aca3f13a21bac4e044d392e62b5c4b644d1920a25fc4b844cf895e131a266c56d09c61372265c56b0ada072a199c333146913265198a2d0a8a17540ab872c898f1f9c3f6837c881739442058e52898b28c4356816d026607ba261ca3b12622b4c4994159945a04f40ac85d4898321ac51c416d946211b40b686ac897f0cd419781d6897b28c43cd862908d912ee51f89b915be270225cc96d158e25d225bc4931475120e2418a3e89671e642e944b1920e24240e544af872628d2249c9d3092628fa256ca2d0bae04e4255c5e303dd129e1d4837e89470d2c01c80b8886710bc2198a48894316f4515449d8696075c01c80c087bf1f943f581ca80af141402b8a3087bb0f7c1ee81c8892f23ec5164495939e11ea245ca3910e22b4c4394139945a175c09c85d2890f0c4417b447b90da28e223bc92d147511d604280b688e722bc45981ee88e31b1c525446f841e29ac109446d8d5228c2235c261028a08e2233c671031e2a040c443a190b20e82232c7450e7e292a231c6b1155a1aba230c8ab114a07ba22bcc5b18e1113e55785dc889b21d451c41b7911e2ae444641b1946206dc53e81b088731854306442b9d0e094474443c58eea0f12214c37f15360dea210cd951b5508b6705822d1c191076754841c883f1cc451943ff87fe3aca20ec3ff1d6110662438a8b08fd103e20785d8882f08e45448234881f2ab42ed440d91fa13fc1f644098ad614a2203c4910905101632689930807)) (q (ReplayFast.packedGroup 6 0x171c51882af13261c2a0adc15b14651c8e1c98a348e3f28c427f88f50cde1c7644c854711151c6e7188e448e331d2c0f7471798aa1b3462b471598fa3212389ca311466189c2d98181083d1c3e4d589a912d51c2e5188a330c4e16f40c085b28e13329c3a58ca888e7370c2398dc48e0f16e40b785028013263c004445988b228c2382ca3507260df416482c30e0707640ed81c88dff207c56a88208de709340a282388dc7366c6d146e198aa1b1462b415b8a92222c0ad85b88c1f183c14046df93d215441b4816f0b711b762ad8ae90acd1b5639a86d48db705642cc4089811214ec05b40fd97a22f3c07bc0f701fa075a36cc28103951b5e0f7834d0f8e224236ac73b14951b4e6dd8dd0898b041c081812309891b3e68582971a19049e093811509691b1e1c9837d05920b0c1d546ad947e28d41c9838106fa0b2416183ab0d5a28c41b28249046e053401e81c90c7a01cc1bc80d308191af63e3888f038e209235cc6b30d6b0d3444546b39572152434846b1871e0df2357c97b1302292a356ca3f075609242e346ab9c6a1aa67248e5c8d4f057c518427d84fa075a352ce7d08b239fa351c42b061a0ffc27582dd083a0bba098c123026212d2235c24d08d51a8639c81ee8d3f098c524469d87022a5c1be4699990a326a34bc69515aa13dc4c988208d2b13dc4c9881e876728b42a8888b06e60ecc2ab46938e7215242dc468f945a23d43474691869a07bc3e3888e8d1f28b42a884ff0a851a3629685548b1f0e3c1c0417f88ee05fc2c74235846a2a0411d468b9466189c39b85bc8d0f06140b985bc8d0728b42f085470aad1a0651f81dd0cff1244240467d8a9a1552157c66509b90a5e1578297147119ee4c4897912e919e651a8437007a0bd233bc1cb0cbe09da33ac98f0ac519ce04b85d9031919c62a285e10bbd197e32f865b039519be40d881f033213121edc913147e0f6c51e466d823204a4089466b8cc2264c4b541c58b22071423b46598ee2195c3b5465183b607642e9408b811628aa327c1bf0076063a324c65712fe25da23aca2b04a611d2322c031028e164a1f4ca310382111423483e90365190e51f849103c6120a320ca39092201f41aa463f8f2a28ca31eca2b04a601e405b463b87b20f5c0e44639831229fc0c545db832617660dd81bf03ad144e32b85128baf094c08c818a82c700cc0b185928bab15f42aa45d385ae0b640e445d1921624340e545cf921617363e485ae817f28ac05f8a6d0171172e6cf8db88a2f367c6d945159aee3632283cd4b1ac114166a58d6689db14142764501995a3302274ccad198d10262048c9689cf320464b44e599023272174c2e918e105560aa8c4c89af30cc62644a582aa311a251cc33188d127e24f85d91b95127e24f85d71b69127e24f85d51b41127e17885d31b1d0bc617185151af10b8e15985011ac50ace24f82b305c60bc4689449f89ce3532159c49f0566174466c449f8926173c661449388ba1734657445d8812172c64c44098812141c641440985d213a463942e985c20ba462e42e182aa0b84624429f83f2004c189829e82ab0b3c0aa8c348583007400d84a3145500b6007800d03e60134160802c876b23dc1da43bf866a20ac419832f09ad0ef636281d10a2d09ce429852d03f21bd42a6840884e309cc138409584e602521b7c3bf07790a7622e829c8123127c048430f894a0dba114c4a5045109d613a85da850709d45e0828309ca2f5a167c275059e0c3c5e1442b8856124a31bce4f1cc518d67268e628c67393c73046319c9a3982317ce271c7518b67138e388c5737a418146219b7e375a30ccdc11ba9184e6df8dd48c1b36546d6460b9b2e36aa304cd6d1b05181e6b78d828c0b35b46c246039ade3612300c2ed1aad0a8e66682a28bf7333c15145f3994a32ea2f8cc791919002e0058c688bbb002c63345db97820b3a13ac5db04ea2e622edcb9517590a4675b829085df3ad414842e79d6e3aea16eceb51d750a161428c5085630a14627400b850a002c6294287856230da142c5db05ba0bbc1738287050a2ffa2edc2b11875149e1588c3885233ae414843ff9d560ffa249ce99092513ae74a8526885739bc215430d9cd60c32181cdfb06050c066fc8300845b37dc11684eb1c0908b61168e128bb336c42ebcd9d0bab362c2e9cd750a2b357c280c4e71a910bb668c82ec85d7345c17542e59a2a0b92276cd1105c5139e17884ed0a02343c2738d1e8a03140469644ed89da34ea151ccdf05450b4666e82d0856b336c15a450599ae0aca178c5d105e2141466a851519c914162828cf28ba332fc2e7ccab0b9b32542e5cc7f0a0f31bc274cc5905d33114170c15518610b3e5ea828282ab13940aa82e905c22fdc5e982ce82ab055461144e5977e0c3e5ca8ba884f32cb413c42b9965609e2148c30f05220ae4762429185223b32187c30f09ca0ae476144e585223b2a215c42b1d0a13a473d442b88563a3a186c30d1d0613a473c430d88563a32181c30309d63822181c22d1c2d0c0618084eb1c0d0c061168e1485db0bb418084e71a4d0c062808d3485db13b46a142eb85d60bb42738d2485db140469942eb89da3502172c2e505d6139c69142eb8a0234c2172c4ed1a7d0b8e17182e509ce3482172c5011a5d0b8e2768d3c85470a8c171851519d90b8e2828cfa85a3) (q (ReplayFast.packedGroup 6 0x24144e7855c916b28c43c9866e9167099c1308a31132609bc458c4fd0cdd22be41c89d5115b1bac3a848ab8c522292454c83913d2222a453c839147d229630b828091470c7417e474194621d0439746dd8dba28fa3a0c7c90e81228635d85b48c47099c11a460f8c46183a44ec9d51139227e1248210913b1bac40044df89be09da44dc3a9070d12e625884b88a5714ac316488f9a8e353a199c14702410cc61988333149121fe17082e908ae070c62040fd81fa146c51c404991aa28e2021c0430092084214dc297053521ee6e688798fae3784116405d80ba018c108405980b2017c10842838d760a0a1b5c6f90dee072a07ecdc306d63712077c021003e2f445e780fd01de28ac3d18a2c8f431e8418648778f2a28b2199cd71066635ca43ac4b10f7e16ba198cd731ae20cc451a48739ae22a646b9487191de21be46a88cc90db064c531819090d70e3451c45f981da17e45154869946615243a5874d8b722b042dd468d8dd2153c346452d8aea14b4374874c90cb05340a881c8817b02f451542cb859628d2431c09b03ad2176106805b0425216e5198c910a3a326c658475b94562e9c3ad477b8c02332430482d108420bac3098d530a5635a43168d7f0c62364c2158da707fe36ec3bd8dd1083a3794275830110b30c34355c7d50d551d263a48a3889130ce4248848890af28c435b86270b6521264c589910a15211651987530e0e0eca418c849109a072a3a6c84d0a9e155228ccca7195214643a68a4a85770cfc14982bb0549059e0b3800d059a00cc416482f996e324464d440f881e28b2416c5930391192e27e864b09c7138c13b482384ea1c240f7441188222922410c64b0871207e126818c812f28d417c8a8f05ed00be04b802f03ad20663ea8e348a07273c2814817951e0d6240ac53703dd204e51e844b07f5203e2098a3c901b16242c381ca901704742af48058df620064f489c48fff14bc3df81ca852f0a5c51a450394720e74042835881171e542814087810e022a3fec43703151fee3af800303ad062e01e818a8ff304a41fd416f82de16d23fbc11904a608323f9ca35073a19e2003c0e9000d12a649c84a88fdb356c6be8d470a0d1f8e51a803d08760bd23f0c38f067a1a7233ec57f0cf9178605b80590171074662a8c5703a207540eb44ab8bc212aa3efc18b00da0632169ca2d05a62ad429f406f841a01bc10847dd89fe0b4a092c0e901d6292208bc117024a044a3adc26d059e1d6c5dd47db864e1ac23ecc49106a91d1611581ee8d4728e43a2859a85730ae472586370f421a8a315c2b90d4514ae295862a845b14ac11645278d4a149a276c6cf09d90ace35286cf04f20acc6b342e58d9e0b92249c6a504f2124c66342eb8d9e0baa300c6cf0c010ac635282b0850f1a94143415584f21a940aa42858d4a0a12171c6a50d9e09e417144098d4a09e4204445d8d4a09e422e42f184f21a9436782f11b19129613c86a509491cce13c86a509263302174c6a504f20ba2170c6a504f20b82167c6a504f20b3a136c6a504f209b22f8c00b0be110ae15c842a861b0ae4186462f8e6618ba316c7330c590c062958300860714ac6f583028faf1ccc71147d58e6638923e9c5730aee072a3e8c5730aee0a623e7c16502ce0722286c6650a191f2e4bc897d149512b6516810709e612b205ec0bd14ba02ea3e1c845108e072a3ddc09903ad1ee66b883bf1ae51ede51583930f6b00cc05b474991aa1d223d9cca7044632a23d8ca050b8d1ebe16182c903911eb651f86fb0f5727a42b047a98a9222223d3c2490b8d1e960a684dc8cd7281433547a397a217a45e747a19cbe38f472247918f8207ba3c5ce510ebe394a18fc9051406157218ec31d063e29223c4c8e911991e1e51580b914d602f23c2ca2b007a0e7423a47838492171a3bfc4151479014e02985928bbb1efc23b400b8d4a17740058c410385002e158800a8e6738641ed8e1a8d4b2fcc08e8bf4857328f473f86a50e6509e651a82b9008209e2367c6cf146914ae2958a348efb0e7c515477b9d7a0a423bcc57f0a9615523bbc047008602ea026c15100991dd60a9844908591dc629a8c2e8edf28c431386c50b651db60a88120833306640e3888c8ebf251c4a281ee8b07072c137858309f209da3adcbd101da2f3a3acc38f070d1d5e2bf858303951a4e3498a32809b01340904755940624144e242a7851a0a9415389931035048601885928223048409784b4821f044408785428ea7155c08f85428ea328fc4f486dc8e9f17942f38a4a8e9314ec23d4745956611323a1ca2d03de13d425647419462264c27f826f0cdd1cfe51685e10a8a155a39ec44b085917262a585c88e67264c518473184c2105a397c99309fe206a152c2a505190e7e397839f14691cbe46e8a388e5b28b427a87288e5700d42c94729945a17b62a883ec8bd717b42f58a4a8db704dc36d472789ee13d451882611459055e51886b70c4e0aaa09dc13b02ae12d2004c9e500110a0e35b81ee827b221435e888f027a07ba09fc9e90aa2221209bc13f026e12d213acca70e8e32a2136c27504da0a0a392c2c905861c0a391cd4f1ac91c1672889471ca5009e05d8027016d070e62a81c318ad1ab651987230d3a0e0447b86ad0e0a27a40ad87250e4e28c415789930cde1af427b81ee8e4f09242e347258492) (ReplayFast.packedGroup 6 0x1d263df874891c320ac0f744eb84be1a9220ec7390e6e1b5441481ee808313f4020438589d6107217cca3505f21a9417e42f981560e12051c2f505f2028c47049ab815626aa1c2c6a51492027c1c249ab8d4a292404f837e92cf274c4d5460b93ae2764305477b93ae27643bd42b993b223f44b382b890ff274c5c9887e845b275c4e98b93045918ae4ec82b88a2b276431542b393ae145212bc9d31726095c15944939726274c249460d93ae1832210c9d7084105565c9815488132e4c4e9840888bb2e4c4e9845c894b2e4c25247339726274c39942e99726274c174426d972609b222bc9d308ad17c64e985f08017274c0058c79191d0ffe4ec83fe883b276420e4a2193ae364250fc9d318ed28764e98c749437275c6c94a198cc21dac3c98a328f131f9c3c4496592d225943b54a17889e155a1dfca35006a0be41df872b00ae1bfa50ac34d036d284e314804e8b8315bc25585c094230ea41bd46a18e6e1a82016c0350059283e01a804a941b23d4397478991aa28242bd87888d0728242bd876a8cf328b42b788f50d061d0a178ca35072619e2171c9d313ae2e4c171851513b60bc23afc80f04021d7a405c11d0b4a2b944054a0b996631f427349f5932a06320c5ca35132a25fc0c549f3939e021451c49f189fe04e433749ef843629224f6ca3109fe264c2e244e989d20ad24f3ca9305e51f7651688ef0fb9218e030802b10c52796038821493bf04e440049db9ab621ca4eccea5113a3a9a4ebcd8713ae361c41e8d8893af28e419e8d8884473284417421f8446087c0eb414b8cca052c51849d398d6077c63649c387260df24e0c5a104ed26fe07184fd10d521666e88858937b206472449bb8c9a26624dcc507136b140427649ab97260744077887e934b0ea41bf4831839620c42d7486b87be1bfa3adc855109620e4435838285c32e4c5168bbb0f460b82167cb93059e1d6a4cfc7d71ad121664698858933b0e3c1c0499b8eca32f210cc31104320c72167c2cf04da1e8c5de499992e62b644b847ff94721a8c3ff848a922b199c14046cf848e077413f46a58712245205fca2b01ce02fa25fcd71097e35ca24fc2b519623312208cd71082235ca13cc1dd046d045e3ef8117006a0722116c257045a1a943678279093e378a15ac257056913b612b84ec85a3095c16845fb84ae17ea151c25705450b8e12b82e285e3095c1784997938e1d3a438c57110e1265621f8a3493230e7451c498d91960df2263ca3506720e34263404b8096164a400c8ef0cdd02fe5158037017d1dee12b8c8b0be6327c15188b10ef51aae42588008c17353c6b584db0c06364c3058da70c2636ec2958dd10c62234c355862a930f28fc503884b0ac126162b787730ed5260e08080f5146213fc49548a592122292458ccb5105e147438a48a19212144a407c80f0efe075a389ca3109ee2282385ca330e262ae438547e994621fa4458498194661e4c1b581cb0c52107a4bdc7c7112a06da4bbca3109fe1e640b648339ae220cc6b949679c5238c23fdc77f0ff51a3e34789638f3628b238ec48f04b51a4638e869092c313dc35d85c4902b205451c495d800a07ba3fdc80f0ff5256e03f80c0923315342a14815902a0ca236cca39112a246230ac0e301ea191c30a86290db125663328237048d255e133879306c92556262869692a709ec1378a31048e171a485ca3f10aa15823eaca3f120a280c485425799a6095c66842858faa0a144a68c4a850b0a14631494d98aa315c6218a871881252e22c8a3c8db3174436c494986721ac24a3c4b7139e0d624a1c5ef0bea07ba4a0c905147518fe133863f082d24fe51582490bc124f63e484fb039524e62a88752864728ac19181c885430a841464937947e0c4c33f41c18afa16040e541bd838206f452449358a5e1552443c88515b6221a499c8c705960df2498c15f048116662cc892f872a28d2496c2470e0608da495ca3104de11b2494c7950ade155a492ca0504f61e542b7876a9247092411b492191da247647b837e8083010413b491b810a083248cc7c10d4510e60798438922f0f7c325491587222922489c249046d244651688f50e5124361098a710429242e42089008873142421c435d94720d6c538835c8083010451a49038fde1fc41e74901939e18b22f9c5f31922327a47fc2490c5f0774120462d947e1564567855c86070c0c31742e5860618b215ac2b505c90ac61588c628fab0a14632462f8faa18ba47ec7d51c6d0bb61168dc91bc50bae17586cf05da3562467c2eb1aa91f5e1758d52845b08b43eb43019bce0c02462c459147922764f68a3288b3265422c46518492194410648758962233a426c015118903fe07f88748ddf0924381823a8dbf20e444e4503896e140a18fc31f147d12b608284ac8cdb1b7c51942af8cc20aba2e7c8510b9d0b3637785310ba9050e0a1866c82c70b340b1482194560e3c1b0429f801a0a7a199c04b06650aee1eb82ba8e8b13e4410467d909a19f2208c82b097e20cc3a2440b9ca2394c2058410801323cc00448fb896e269424144d78a4e135a478c7f10fde072a475c8f711d20e02473c9e90ab523860558a4887a70f4c1ea81c891bf029c52448dd939e28fa469cde50601092e27f846c8487092c1218a48919f072c13786290dce2292462c63b054922be4578a3e917b)))) (q (q (ReplayFast.packedGroup 6 0x72a280c50109d929de0c9811d08ed29d6432823694b32e945158c2f145a2eec3d1887e92e725cc52c896e94e72824538c7e712dd29be47e8e4894db066c1204245848a090252ec4ed04021406509850092cf2e946178a5d08ae00144b34a6b9cba145252bc6e10f7123866b88d731066238222eca311886070c22e4873985e28c462181c314ad1fb651088730fd929a64b78a3a9307097c381824088b718a44c1426b84d6116a0d4cc430352310216ac1dd046d013616a804c94cf0f7c45a4a659ba2368c4698db7060621ec15c444f946a28ac01e8393089e13aa4e9ccc905a1203e43f89d28e7f39444078e52889f18f43d743918e7e12ac227425587220952275ca35007a13aa0cec19d03e2064a531c27b096225ca530cc5f143925be4b78ae512d5297e38b8822928326544a0897294bb2e945158c2f08ae21fc37084e094b71c0c4384901947e2414480445f88be13b23bcc3bd18ad14c62988778903f35ec5104541807a207a24bc541092d2966165899509d5294e6588a5294af128c22b4a5583c2078c0e447798dd21de2529cd65198a0ad46a7497592e22b244ba4a519b32182a521c4e90c15083e1078a790421286622b8c868d4b1a9417e424b8f32092a509c45709cd26e61388cb108ae1ecc0e845538a8a154a0c8c9b9056502b66bd8a211b45029e05380ad0321282e123814510d9276651389c9800a208a22fcc9114662e945158a2d1776257c3d187330a02147463e420198aa315c0e88201145d09c664389c884d709ac138845e93a70ad46438cc51393324442d8c9b141525a66db887a92cb273c4e24961998a0ad24afcba5145628b45dd87a30811228e4ca899885fb0bf451a471d946a0af4451425584aa1c72451c6a50e3a228a261c4c3023a064a17ec2fd14c60bea48bc48d0639229631888190d531aa428a409d848e077404e47a9848e09e2212c04114561094178475f9ca21d7c729478d92c228c23c4c1c1039613ec13b433386660d3a3b7c0db02491d0601985928a9b072c166c54d05991abe5168a3113b213fc47a89188d2312342df464b8a0e0aca297c6e70dd2072a275ca3507260bd2266ca31145a13fc55d88f5099a15ac3a044cd8a8e12d2250ca2d11ea15442ab442393921b7220dc1cb03e61332140c62905010f1647a8690877f038448b437591321ea205ac6f90169074e3c6879d0d5d04b66208789146101060208839147601045198427022e04b44e786cf0ea104b64e78905140a27a44e2411783be1bec1238236809f0e941c4837e808328ec51f8041025a28cc3678425084e15dc2b78573145a12c408b856f145a15cc212842712d228f41ef844b146a07ec518834f0f2618a4027872a822f28f408b844b03f6199c518834f0f2618a40278a42825b28fc09686ce832b28c42628694825b109451f8041147a111c220857b06fa15bc5168423084e0a2c24c824703ba28d42758240822f15dc3e9832b148d010651f80410d9d02c61cf88d506f9028e32e86291149010651e8a3b147e028c02080b10cc228cc3c9868f068e02d40ee8247084e074c1e2844b08920d1c1a183451476108c20d8425084e252c08b8423084e07ec18c812c822f0d3c51a80350e56063c027876f0c520f7c51a80350e560efc02b811b022e06542e241d3868e02d434787930cc2108c2128427143225944af81dd148e04b41a781f303a50c661ef85cc83a7290c50981ca825b07ec43881cb025613f41ba40b58a9e24d2058c423083610942138a310e7a28f2020c04103ba28fa020c423090211fc05880a314a228fc51d848f008102761308240808328f405a8a3306be10943a1837b11ee0df404e8a530cc21e4c123839f0836109c4a5844b08821c2c524812d0082242418c86610b6611b40e984fd06560fc44e98914808320ec19583df09fa192c02085c503a6063a096c44b1466252c35c815b09ee047c1ba85c50cde18a409684cf07be14bc2504a538846106c212842714621cf451e4a51884a0c2c3a1837a814728fc367876301451e2625287888a6f0d3429b848a949f13dc51b4a4d89fa09da522c87509fa24aa511c8350d71028e4a58a3f0146109c2118a3b148a1b3c51983471462077c37c8acd09be03cc0f984fd1256288c1a744df8dee1be41ef836b0962291a051ca45147e1b3c26f81350846077c23f80b5147e1204246848f1462198420d8425084e252c51986f7159a0f7c19584fd0c96010405185c489bf291451f86cf0846077c33f8a3b0846077c24084b7084a252c51986f70df21d0c36c83df06fa0e7c2e686f90dee0f7c5668a310cc20dac27e84df1499028e0c781d3014517363df89070b9929360b68814948f1efc2e64a458836108c21284270e7a28f2521c72b146923e60f088708f13115c3b8887e8ac723e42b14743906a1e2239fc73f0e85290629785c8946f1b6440a44ef8f7e11ea26fc4ef09bd28be36286cd03dd05be0c0816e94531efc2e74553821604242558553155e1cfa513cca7043e32a2256c4ab095a13cc55b8552944b23c447688cc89e313c426fc27b09be072a4ecc3df13b1288e09588718232044a097c3f70519045608f84a1022a04b42e2411f823e04bc2e2467f947e0ce433f46bf94061f9c43841958d7e06524ecca3109fe23d409c874093af0c141bf49d3823a0642346c5750d19) (q (ReplayFast.packedGroup 6 0x203c30542a58bfe2f3a144ca3d08aa0a245198a3114561dea144ca3d146a00d415c8289054a0f6445142a5940a0cca144ca35057228f415e8289005a228c152814d12590fde51887e507be202435543338886114451a88a3029a28d401682bd054a091c4c186a4857328f42218451006a280c5048289046a097c352422d9aca207c4df86191b4636ec6db8dd11b9a0c0411682b886270034749860b0626190c6cc43198eae1a3a0f8cd691afe183430989ee825f0ccc1be409f807a0e4c05b4035825e00d44e78905100a28ca01aca331296027c51a803d025e0c640708035147a137c2a78a3507ee052c3308a31088a114c53e81f087ef28d412a8253072600f44a5896f14e625cc16583db017202dc1bf87e3010e03642ea8a2d024a07742424391851a0fdc14541f184aa094c0fc8393007a02e405b81f1010e17545168125141e1264246834f0c7607842df4211892202141084305946a0e4c182412f813e252c0ee812f120a106430a412f83ba00d404f8a35007a28f41c986150c7a05340a88a7b10ca1ebc1a7812f153500d63bc803512960e4451943198632176a3bcc09f12960774489814b029a05444b7834f099d10663d3814b128228c2184c0d70ed90c1615e82fd060a0c241c3876d08311a4624c8690813f027c4828779139e20145194a1f8fca28a23bcc09f129628cc48289cf13d2271437e870107be25bc0a587a8813f287c515809f129628cc1c8ca2d11ea15bc05a87790f2a15444bd83df0722189648486f70c22189448a4a478dca261250fc1dd143e027c515877b1465287e518814514391dee51684ff0f36244221fcc4103520514535409f813e28ac01ac94b013a28c4330896f098e28cc330896f0fd61f941658a35016a1e4c26f83df14c612c40fd8629122a10fc4958611124e00d4527409d828a027204fcba5059e146c51e809f15420f941ec8e3d1c5239445238d5b192228cc65e8e931a8e28d461784d71296399414382850f52077412a81450296054411a8c4112de0d3c06d825f0946131c3f38483108236646ec8daf091a0cc43bd409f974a0b3c28d8a3d143e356c04f4a47947a0f5c51a802d07560a2204fcc91146632f47498d47146a30bc26b894b1cca0a1c14287a903ba095433f84851b5e05140a5814d02a208d46cc8e29188225bc1a780db04be128c16587e7066221046ec809f081638f43bd4a1f946a28f415e8451088600b415283ab046a097c352ca35057a0954242831d0d4927be6b28929103e36ec53249039b7a37422b1c9eb0ac519d64f586748bb725bc4b987eb096107c6515839303f2094c01e85e1016e1e1c04385d5145a0494507863b11f212143d781c903e20a842ed48c591322232242c499091a121210cc219042e0c7218cc667063209ea04fca3507120e0c04f82fc8ff704240818814816b15cc05a477994d2199c2e6827b0fa602d23aacca7195208944f744ed985e26d427687090e3b1de462a423990ca08e2355c629125511e672887fb1ca50dee4f4875485ab31545178c56851338f46178287147a11546208c4b1cca28d46a38cbd050a002c1f283d91ca238a41bd8a3d14760f6c22a8a31118a1c744e7824705aa199414486ab14650dee6ec82bd151a228c5dd826d0946210464585f307fe36bc1bd89c3068a29ea1bdca5912063a4c23c837b0615240e6a38c87194220bc4e987d71b32146c305827112c1228e01683a90e9f0d3c28746ab9406240c355471d947a28ec1eb83d907e60f6c22a8a31088611444628a35057a08d413388a31456091c16a866502a221944cc834f087e25e44be84830c8612dc24686d90e3a097c5198a2d0aa223b42b885570956189c2d981810b6e278c4f5874e914713ac15788a286270c4c52849d793ae0bf250ec247046d0a961a182a4943707bc1a6856889e315dc07084f0916703cc07088b28aa7154c516461583ba244a2fdc1010dfa18520b3c011001e059a175c5fb05d50a8e15182ea8c0317ec30043ff85461802173c3ff05cd0b761ff82dc8c1b286c30649bf943636a2494ca1b1b4d0ac61588a1e850b0a1450f42d199960b42420cc6114391dee005877a87230e44516458391e2160a2aec55d147d1afe42086be909b20dc52343bf81c60efa405c0e1137d1b9e4948a2c8873038421c40ff81e603fa298c01110990f861ed83e0887b210c2984255887a0952051c6e70145191e4058a3a8c1f191c3074a9b83ba091c23f8345068629d2016c151005921666dd8858933b0ce44ce4a9986720e3c34e408b946615440454a979ba236bc6dd4a0f8592283a399c7950ea513b639984ec95270af41c989a4941f051c5074a519b5e29423b5c7930dca1daa1caccb109d100d651a839505ea00d41a780b0952336bc6db4a8f946228b43cc86ae895b28b408384ac951b0ce4156449393ba1b6215ac49305692a2e0cd8a0a8af315d42bc81ca94d7091c0ee823c928328d4292894109d52736365847089cb115c27246378c6e29aa253c2bd094d10661a2834310ca1062346c68d10e915764fb89cd0ab9289646a857114492a2635085ba944335f45104a87945600f412680b885730c0c15c4a838f5e1caa540c26f07be100a22dca310f36116a055c0ab05e509ae03a826a94f70f5c43284dc8fe32f440788bce8fdf1fc43f7887494f309841204935926a) (ReplayFast.packedGroup 6 0x29e2053c12f006a0acc5048a3503520e4c01e8a3d0c7a1e1c05383d90c761ebc1bf80c90ed9029e09781a9146a0e4c01e878701d228f401a82b3140a18f412a8a090d22066416187af0232029a055ca35087602aa235c9551461029e129886511fe029c3b74199946a0bf41bf80d9135504be01a82b3141228d40d4894b147a04bc0cc8a32888709b4251412f825e0f640a1412f941e094c1c9803d025e0d3c2354199816a282451a8a93140a2b245188793065e06640fd83d907be19fc2e687d3039613f40b68677069a16c42424199816a094c5048a3507262a4c564803d08862b2451880b50f260cbc50487610dee137c1ef80f303e613f4405834f02da11b433b83810e421c442d585a311ee066450d4443888611ac1be44858b56122a235c3810f5e114603c8073089f03140604443946a2a4c5188793065e0e4c1a2834f0f5e07cc275837f0962265447b897507be18a448a846d0c22200c50a42b3946a06a41c9803d12960c1424281dd0352093451a8393007a28f426e823505120544159863b00f201cc06180c0856706a42358a31055e252c51a8393060a09343d2828911d608d413384cf032a173412f80db146600f401a8a3d056626c44e7837b0d590ace23f835f09321ae4084870b116611442278d47197a30bc1438285001631f464485f307fe324464f8a3504aa06a42358a31055e252c1c98305049a1e9414488eb046a099c267819504be036c26e81511882312c5198d5b006a146c51e8e651d2611fc24089370d2236bc4bd835f07d612dc6cc8e290662208c38f86b91ca238f43048cb5177a1b8421089d304da298430987d70946110c159444f84aa113c29988de890b07742424493945a154447a84ff0f3612d44bd8942890b28b447a824d09ba08d42e382890296099c51884cf032a13fc506816d0cde1f1c1a68137027204ec2a384cd0ad2250c05c44518dd221d2221cd69087f35fc49444199b5e145a1c8c1e30c76078c0f087af03920d3c1c8440786720a961c6837c835307740d48a3285130d0c1a28a74835306a4515877b146228b46218a3d0aa2351c47a80350a3639941448aa107ca38f47148e51054a2824502856f0f2a0ae43a98d991d2637646178287050a2e9416784d714560b844208c8b14b2321c650882f038609c416887d7001617cc3008c9112be101a144cd47185e0a1c1428ba5059e135c51581a905c221046458a59190e3284417877b1462070c5168c4304e20b443eb8551001617cc30088f5006a146c7328289141228142b787951bb23a4c33f87530aa636647148daf12f6208c3c58e3d0c1613a4648895e880f36bc4bd860b104613a2152c2470b8d0a260a28a1c83530a2401a8a3d035228cc73283d707b20f947288e291c7a2a846a38a351296101c50282b9013a0a9451844079ab630bc5d282cf09ae28ac4a58287050a002c65e8235087e1ea404e8c9104ce036c12f84a3029605444328841069e322c47d85f3193e0ffc45889d30fae35a4301840713620dec4fe89f713521062203ca3104ce07e419788fb04aa356c28d8e930c86120c6cc86d9091a10841988d7f125218641598c7d0412028c2ca83df01a61734287868d117e22e43fd87e8835328cc01a81a9051239947148407140a19fc6a38a3512960a92203c09d14610ae619c840685671b644118d991922321464d822d12c2353c6b2881f1b4636f46e882e50c62145472e8e491032234c1808dd91b9a22e42e58a3705661b84280850684b321044588c91190a096464d822c854b1e4c6488d991b5e28147498a091bb228ac05a89fb159228046ad8c2f174a0b3c26b851b050e0a1400587650ed202743858c410946210464585f3193e22c4300832f069a0ae419a8bbd12ce09c416887d71ad2180c21086130a560a946a784e909ce31f44ee853b0146124c51b86a307be13840f786a10f7e10242a4841f1436260462b868913810cd63c984ff11ea116c3388a66865f13dc262846d0c5221aa15cc823069a1f1c3e0897b11c6146441484a8854b356c26d8d65125236ec6e888d3103218ac71888791b9a36dc6d1881f1ae235cc41983350ebe18cc71e86a884b3356c6a38a3513a61f5c6b486030842184c29589611a9e136c6b289291b76374446988190c5638c443c8dcd1b6e368c40f8a211ae235cc419850710560cbc4118a5c845b09c44dc8cb108ae001452f41a9851228ac51a8035129608d41338261035226c44e7837b13fa27dc4d484190f5106a66a38cbd185e2e9416784d7046a06a4251884119220a1c1428c8b193e22c44e987d7051228d401a851b147a399415c88bf118e27e44ff85cd1d2632f46178ba5059e135c11a81a9094621046488287050a322c64f88b113a61f5c00585f307fe356c6b4860304c228c412f80db04ce28ac28d894b1536095434887a90cfe0d7c6d786bd0662052c0a681511b3235fc0ca871f069e108441186b9177a120408486e10c4e259c25b88b3055609c434681830d820604361896118fa142c6a78259045a292c1528bd0883328c40a5814d02a21c2c1a7850f11ee1ae40ca84f70596131c3f5833388da171405886290d9611c43ff42b99b5e37647498cbd185e0a1c142800b059e135c11a81a90946210464585f307fe1ea433f8e29029a05446cc834f08fe143c1f580cb01ba394471e8bcf177a))) (q (ReplayFast.packedGroup 6 0x20ec32f870b1bb220e474981d50a36356c6a38347185e0a1c6208c4b19220a14005841d18fa322464f85f304ea180408983db07ea0fcc1f283d91c7a39447148daf0a1e03641d281cd174a0b3c251822d05a21f5c6b486030282351c5198a31185e0a1c6208c4b19220a1463e8c89193e09d45d282cf094608b416887d7001617cc30084590f260cbc12a8a950a4a1ebc1898769066a2ef44b384e709d21d5441180ab000a00ec5134141880e3664210861303ba14ac2418631091a0502089cd47185e0a1c142800b084e116406d8135068e28d441b883b106a28cc0ea8a3b083a31f464485f3146231046258c91193e09d430080411cca09543c9865f0e16376441c8e930a36356c14583f9093612641f58daf1c7a39447148451068e20e4145849909360fe441a8255007a094c1c9837d01560b2409283910182120403c82050f5e05340894451974a0b3c251822d03ba0b4407887d71b3235a430184210c2614ac3188140842f28ac01e8393039a02ac28787870516036424c8124839b0f64287803d04a60e4c1be82c90f5e0e4422841418a2a3974724881911a637446dd89291afe1ee4198811b042e07340a0441d9462197c519879310ea1fac27e850f11ee190c45a430b904e1072020c04105e228aa182c3a90a1d09ae1c9837c83ab20dc25e4135884e20e451f40db884e0c1451a826b136e0d1c09a81df197a116461782871882312c5188c9114660a14005862b1bb2146c41b850f046a0c2c3678e6503aa0fcc2418a3b1c52351c06d877b1b5e034c06e8bbd04da128c4208c8b193e17cc1ff825910ea07cc31d82090b290756213826b060a28d431586cf1cca0d1c5198a3103be26dc287830b1ab6036411a851b1bb232f422c8c2f050e31046258c91050a002c240847f0932351c06d877b04be03745de826d094621046458c9f0be622c41ff89d30fae35a43018a3b1b5e3a4c33f848f1c52366419881d48c5720d42134305884e20e451f426b8c56116431b8427068e20d406dca2b146a00f412686c7060a0e4c17882350a1e02ac05c80db019609aa31bc427107228fa315ca3b0c56109c51a80411cca351c1a38cbd08b230bc1438c41189628c46488a33050a002c31b8dd90a3620dc41d88390ef6143c6d788f7075238a40ee823501ba2ef413684a31082322c64f85f307fe096405183df04ce28cc43a84fd0c8622ca12cce93146631f40788d9904b1190e40d88810d2518de460883f1086230c137896e84eb22c413a871714c118ce13382348c57109c41c8a3e884f28f421346118f922832116cc7d192228cc4208699045909d665a89c904e915762a8888a884f109c51f802b1475109e213802b1475137e3308a050cd61dcc3e8876a88e300f40a685d6884f28ec51985cd0ea227a42138459120a24042ae89fd0df61bf438081df13d228c450f8235079e09bc540826709fa25e449585c502da1c84238888915aa22a2213c4df0082109c51f8a2b0b9a1d440ef86fb12250a9619382a48bff0d34365850a8bab1e4c33085008b9b273c51d45b58e06248a2d8c2470e0608da01aca2d177a00d213accb511621ecc13a42e79046000c51341f18bde15a20eacd691afe24a46dd84211c7a184c29581f11a9e25841388dd108ae234c62a8c570e2e20640ea8e490ebe18da148c2e7052116ae518866104da0b3c5de8335174d04ce518869509ee04ca299c88b15aa2222280c7730d0513b61d580e889c328cc3c986e50355137e0158a3a897b28c451684ff11ea137c34784bd038104e627f813889bf1e6432d865f03822462256c10509590c066e6830089b728c4516879911de277a261c8cf1ad1124e6e78300835728cc3138737035512160a98614884b2ae420f414f829e21c201acc91146631f46208c2f174a0b3c2518a2b1462259c2738034826704cc2da402b884a00aa1e0c3ab049a09021bac7df03ad0bc651a82c705e10bbe37286a10e190b7626286fe857312dc4e7848085670b74177427583a229820d5c41f15721a2a0d4c85b12c1068636086c314950676516855111ea043c3c4419b95aa0dd20c9c7d71485051e29c85490ad104be74981f11b3203c633f8aa10571029e5508480814b0af444d4035936a09d43d984ed17a22f3c27080f1000a289a015ca33146a00ac01a82c305920eaa01aca350352252c15980a7072600d4504812f014a00ac4fd8a05140200f451e82530722066c3db8147033a1912015c02b146502561da8095078102965188a2d08b61a3c2be8484805728f401a82b3140a28d471482550352094c6a38c2f050e0a1400580a7177609b426b84930386298464585f31922327c458860108a63a4c4fd8a0114120e4c01e851b1cca064c439827105a21f5c0cd863d0f0a1e1c2f080b71b3200ac164819f0f5d00ae51a803d015637646a382fd014a00ac6d787550e7e38f430584e909ce051463e88ff040e2a2a0cfc63b0285066e1298a2d11ea1e542a880b512221b9c39684fb0b3e16a42f385e90bca12c40608085028a122c47f88970a160d340cd87cb1276130a0c9c253072600f40d581a1033e1dec0c9863d02321ebc254c64506a1124e0538a31146a06a401e8393006a0acc3bd8a31145a2b244a5878712ee124a242ca2d151e0f7c2e681c08333241c426412f946a0af44eb40a783ba029a074c24d028a) (q (ReplayFast.packedGroup 6 0x3cc2784427884e28f21c8c993137505ce0b9839083c3078451f422d845a28aa0e6c1cd1459027e04f8a2a81e303c451f466b8d2228fa2eac6e50ba9197e3ca8a468b7b042c3fd4559947e159457085588ac71d345194425946610942de4335866a28b2097c74b025d0ebe3cf8562816b20ec05a42cd90760b321ccc399075d03f607e8dc283a30b1c203401d803a00640e846458046007c0e845d7807a175a321c4b713a227cc3fb46378a2a28ca23dc297052628e423d81dd0571125614b8293092a28e22edc5db14710d7e0ef835f135a11fa1fcc3f9147d18ae115853c8c3b272c4cb460b8ba625222d5c11b0b5509f651d890509d103f66e280fd04f912ce51684f90b0212ca1aec09b06b9182606480c08c0b212c7328a35107228e442a83168bb70a4c1aa45d1945620841248703019609022d5c0610f7506be02b8728835b06b453f81ae8a2b145451f455d807a28d22a0c4370a8115363db81c88a7f28fc503884b0a2b0cbc57387ac838f27442b341b5836a071c40e44e9896e12442b24499849212440ee891a89030774248806e88ef0d7c4f4847e84e309c44b0445991d206da1d8c8e907610f9e1b983e680c7020c031820e88af094c48d405b80b6018a05eca2b037617641a58081810202f21abc9d10ba22712031ca3900c6205c1ab4453990a28cc65088b08473093411c435780c6016c1ab445187be1e22138c2cf0a4e312c5308270889328cc3ca866c888b05f42d2439987321df2213c3d110251076476855c87f31bec2b043f58672242a15ac2cf0a4e312c53084a308ae09c463e8c9105690fce21b877487d728b41af8a330aa20eca1f2c7070d6906b613381ac87bb23b41d943219456094c04f431b8842184a10cc31b06420862134c269056d0ece3a983b2872306142128686843b097434f4219843a0862045ca3306d6022a1b4c55114650cd629f8abd09690cbe51f86fb11cd0c4e4bf890508ed0be645e8a3e85df23dc1d48844858b241c4064221865615320d6c12b0d3606b210ec221043a075a12cc3dd085907861e88690828707840a141e383c601ca112ca0911e2233210dc173030a16da02ac05700aa150a10bca3b10c20d3430d855e839b1e5416241c582be098447f4193920a20120b0cd5b0c1218146b88d73106635a441587d71046050665882d0825f1d1c4ae821e81b70f6c4b5403b8076036c22a8a3c81b700ec0a081cd025e05840c9883510760d1c4ca8e6501b6070c6ad83df1a8e28ec48481c5146a0b2c4e141c5813a30bc143828500162e9416784d714c2322c2f98a331922327c4588601145638a451d88351bb220e4749851b145a2eec52c877b0f2a23d42b787a304e2310c488872d0aa60b443fa878b0fae35cc6b486071afe183410b8a3b13ba185c3b9853b038a0bba10bcc7d056a353c6b2881f137e18642958e3d0c62145472e8e491032234c6e88daf1b75064e0158a3a82c3252c0e6812f132a036c4ba8141007628cc0b08837107628ec04e825882c305040158a3a825f00ec0978455147904be6d78217106a376441c883b106e146c51d803b038630bc0b08ba5059e135c5308a33192205041a381cd1cca064c16587eb146a351c51e8255088a114c10d82f9038630bc5d282cf09ae298414382851916327c45882d10fae002c2f98601145602740ee877b188638a44af84e9025d064e6d7894b01b6085c41b81cd107609ec41a8dd91072146c51d803b02c228cc64881411cca25bc50089fb1a8e28f4112897512f2064a17ccc91146609c46588873193621d438a412f81e2366471e8d5b1ad2180c7498d4f0c1604bc7288e530e0a09d63bf87b88327070c6178ba5059e135c5308287050a322c64f88b1001617cc3008e93145602740ee875d0ed228b452c877b01e212842a985e704e2310c71e8e291b32178c3c5851905a2257c0c94225813a096210dcca71952089410d82f8847b041430e82ee833b1d9c3b4896a82c3050401d8a3509d60b0c16484ed146a036c10b84eb106e20ec13d8141047a00ec519819d03f61ebc0b0419d907620dc0ce832a84b309ec48484b1033b28b43ca819c847b0b2c2754161828a0582116c03d072602e210bc141005628ea0eac5510b71073601d844b14790586126854103ce29b20a0ca3f1072036c51f8a051466240451d40db8076036c12381dd0b8d036e01d81450e6228b451f8247146628ec4e78839143e1d440ef83cf09ba08f427d80da826b26cc4d7896a822735fc30640db84ce244451540ab879e05841b4403b807628f2020c1e7046900ee2138135068e28c451980db08b228d401d86f70df201042248661015607541d4850e808328cc5188c2f050e310462580db00761b94648828518fa322464f8275001617cc51a81350df21bdc37d81df084e116441a8dd91c52146c41b865f1a8e18040208a33146230bc1438c4118961b94648828518fa322464f8275001617cc6a386011bb228ec37c86fb03be00f417885db1cca1d844cd8daf0b56128c12c4041974a0b3c251804107be3994534899b1b5e0962055c8f1141229a201dca35084e04d41a38a3301b6116401d80ab03aa0ea428740d98e121ecc38e40ab906a109a01dca35084e04d41a380db08b228cc41c883503aa095410b8427106a01047328a35026a095451d8a311466036c3c98459106e) (ReplayFast.packedGroup 6 0x1b94280465b8dda196a2fcc5f9147d10c637684308fc7079c120477d83ba1df2208c4111461108e2118a3e8eef0af43bb451182521442352c9cf0d490476086811c8b0f212c2c3436984c20da2278c0e309e11e3650b8a2c8ec315243c6462b908e1d820b9c1731465136e26d8a2c89db17a4060404b809603a427683430d8d0a8e2f9862b05451f86163837e8d87198436544398fd610e2025c03302ba0b24025426d84da149a289ca05120a144a21cc4fb087114765198c910a3a1b0a3e8c3790bd2103a3e2c7990ade0d9e1b3837e8eeb0b243ba43c3848e0f0a3dec24d013d1dd61c782c3007a0c8a0d6ca3104ce04ac0d6413d87260b1c1bf4123824604f2321c9f30c861dd40e4474b88ae094c08d81d706961d2a3dbc0850fed1cce51681c10e650dd614a843706e91ed62a888ed1109048e091881a8f1b14e439c88990ad1007662a8c57003a1d7c3668789838628c23c1c7ed103d1df60ef875114651de642a8a3e80931f9c427833900922332156c013001a0c9c15645c18ee614ec2e04507903e28844ed85068eef0e4c44d47759322176a32dc65b13091dbe51f88530a290c86515807906411d863808a408eab14bc519442d858e10b23a9c8f711de0e0a389ca2b010a0e7412487b48bf327a41e7856088231e34560871281df2f445e780ef0bf210423a3c74714651d3e4a5844b12dd1d360a2873081cf039c3a5c03701811cfe381807283ab27a40ea473787260af44d24721828a0dda211c9e108451c7e48284d2892b125451d40e581ca256a320ca31188214d437b462b88a6274a223c24714e9092e1258a30848b097c12244418882111c52444e7939e28ea096c12d09cd1446095851108d903f631580fc8c0f28e41a0864082870f640a146038c06181c4ed8d688a6314c451e408b8c52022a251c2cf094519c651884ff0f3619c238eca3109fe1e6c47787e70ce319c433747178aa223d42ef423d8ee614ec4ee823c8e2b283c3a741b58f8e06d440d81b7068e133a2b9c5770ae621d2388c26b14691bfe41a886e8def312c53046e38f5e0e4c1be4691947e0ce4241444d889a24bc34846e182a6045c5194689947220d422644b98fde12e22c1c0f3145a1e6c2c188ed0d111b563e287bd10611b2e4c98a708d87327c65a46c18fe2276235ac8e90d711aae49382808d2b310c5188c2f0d291aa637d85648d4b12dc4f983548d0320d43408a388d4715744ca86a314691a06425884f0d0116865028a3e8247048c41243dd945a1e542a883dc832728140c9459d8ee61142280c52d04f61402245c5a10b3a122a351c9e705e902a628d86e28107008c00f811b0bb2282a02dca3900ba020c02d80a88c9f26544bf864e85eb26542ae82f48aaf28b42f388e50aad1a1630f86848d3f0a5417e40b9817228fa34ac1c30569136e51884ff09b516fe44e89e90b7d194651688f50399182e51684ff02b10d7e20f835f0b6d174638189128b131474519458790721f8451c41478d420d340a381ee897728b42a888ed0f2a16142ab4481945a13fc47a879b0aa212d222cc1dd0f05096e1d68124849f093c12d443589621922218ca330c521e4c35084248173241405c43f58f8e221a1c5c53d000603f208ec34d0f8e20d422c40bb9476047451f8a3313d20e2c2bb8589023a28fc3b18769120a28ac1c78a3f0ab20fd425d80bb0d610e2e08e8a3f0ed228cc1c58a3b0a2a215418b8a348717047451f8a3313d21d8c2c38299130d07ce1e48804823b054c08e815303e616042c48577145a28ac4a4899d05ae174208ec11d0afa161c2b98a2d145625244ce82d705b2174208ec11d0af6074451a411d947628cc1c5803114621d8c3b38769145604740e587c90862149451a443192921fcc3f382971061047614088ab023a12621c5ca3b0716161c2c484b08717074451a4263810a120205cc9d10ab102061c78080812b26244c786d48063182c51d8a330ed2145451e83d10ca20d1401881430ba500c651d80950d2a194451e83d1013a28b42b78a2b049a054c51c8a330ec61da43418687086210d40ee862f0286078412e8263069e2924018838b017202841bf46958b0a15ec51681c514551946328809d145919462c2856f14561a6c51a460b8d2a28b42c2860b068e19445158a350d370b1c4e146958ca228ac0e2860a8ca3182c2b7809d1459182e04a8a39107228fa04ac0950c1616142bd884b145a28ac0e28a3e8c170cf418b8a348b5728fc1d580a68177093425b89d113e6251c32880bb004e16ac1aa40958d2a1a7c34a869b067228f41e88153049a1ac454c82d705b213b41d58a2d048215bc1318143012a182a34fca2b0ade0274516469b8b0a15ec51681c514551a5651d8a330ed2145204ac34503ce28ac1c7829f00f6163c3bb80bb011e028404a46918b361a8c04380b68d1b28cc1e789e91089150e43284dc86d328b413383690a85106643c84191b9d1a262a8810e8337152444c89e91072066c45444d5947e241426a468793d21a1a0ccc7e50331029e51f80a709051a1e41c890512c918be123862e810328ac1a5808103ad1a0e0a4873c8cff1c24519440f945a15c4476840e85630ac462a8285050e30bc5428c56842f217c10b4677906a2892228c6fb12490ba613d845084e30ba4138423d821a08f21fbc80707ed0dee425837a89e3))))) (q (q (q (ReplayFast.packedGroup 6 0x9840224021946a00842ba40fd884203f22efc4c30829142628484d28aef186440f852b0c62368c21589030bbd15d639287a6862715d437f40fd9ab636bc07e4291852e28ec30f89d1062503f66a787f51aca15ec2bb852b1b4618c440f842b003620cc14880fd0bdd19d64568a3e8bbf0a4446985de8b5f10ac2d7465b91da24e2154c2a903dd1836732830c8be71e3c3cf8a4a8bbb28ec48385dc871736bc3fa86d311a60c0c6d1838a875f27fc4c783ae89270e4c3d78386882b223c306438b9c5236bc71e8db70b06234c4de86350c8617ca176ce3d147a124c4de86350a020acc278830d1cba397c7288e530e0a391420a8e3107160bb232ac02108b1190e71e8a3d1cba397c7288e530e0a391420a87ba8043008451d46218f2e19d22d7c5af052117de0e186f68be714042f9404b8386012a117c6130da614ac11745f38be60aca2dcc42b0b71177e4de85de8be70c3427845ef90b20e122f1cd470fad04fe3e4813e8aef15ec6db852b0aee18c4469842b137a0a442efce5d0b5d170629588d30c6226f42158e5d0b730acc2d7c30d07090bb66e682ec8b3f23f472545839b7a374a2bdcdbb0c4115de6dd8dd28017002c2f9442b9d2210aa1c2ce9107091406749842a89e33a4c1c244d7810e1552254c4b7139e190a228c00f14b510be0068a82809315ec024437b912610ba02dc7751455010e021805900b50c8e375837a85431f6451c41b98f32196a0d8c0e101c6160a040c57701010476083811c82ab1fac27840e9859e135a067c7950ade13d205ec2c90361012e0aa8a60804328cc51a803d0726033c05e871f0e8603a43ca85510ade012c1268021010a1fea074c0bd019e1d0c51a871f009628b2067ca3501d228cc05e8199049a0e4c01e809f045a033c3c287fd03ea23d405e86df033228f42548021014e0cd40e0883d0bde17d4312897b03dd033e3ca824d045a23d42a8871f01da033c25485df0b0a07040fd871481d31c7c04e8a2c817b06e44748a39147a28cc372837b01d216143ca80bd146a178c28040bd81d228cc22881b9141216143618a39147a1c7c2548651017a28d2074c71f013a28b205ec0e903ca079c126814506720e3c01e8a0f045a0c8c3d7863b0eb20a8406480bc83231dfc0c841b9946a114438f8a3906720e3c51986e507021ac447b82c30592167c0dc871f146a012a0dcca2d0f2a15442d7819313d200240dc885310a216e4254827b0e761cd419a8639150e17dc3e545af946a1c7c51c83390d620b2451e82c3102d167e51c8339147a12dc4e885aa866b28b42a88334804328e44ee8a2d0f2a154447a86510f7a1e34254859f0b4616a411e85c1069a0082228ca35147a1c7c40441b991ea15bc13986f10ee628cc22489e90aa21e54228869309ea214448787c90fca07bc44881b90b5d00263cb80088a03140400088168bc7051450782c90e56015c0e644f589ea178c38b44e3946a0e3434f40818caa138a010c7c109810066010801f0032020451545fd97a217f45e7484f8cc2264c4b741b1854a205a022c04503611dae330876a908f27d453b48439aa235943c1432394560e4c1498322908332a43a38ca6906f008c01084be9067040c08288e0905f042c08688e08037006400d84be8feb351c41444a989521c7e51f86f1105d12a60ee84a88c73281438f422f91a63a4c45240bd845e02f40d844a9945628d44198639106e00f41c980570fea07ec254863d0f5d20de5158a2d01d118e6515863901d228b231cc833059a28ac51a803d141228f43f384fb0fea202425888a1103a09344ca8639040e16ea3dec7bd145920ce51c8a35145602142dd480988960f440a446df940a241436f47f583321fd20a4c149101120c6541863a8cef282433b482f940a02e2415c64f03ad0eb66cd843e854b005c00a87af054906463dc819086f727441bd426989360eb413448299a9e1fca3fac4fb0441141e28285068b5b1fd42d647f38fda1fca024c8e900911dc66208a3104da12943b8458990722712052c339071a02920c8c58903211eee3dd8e30904f31f438e47d9810a1f6240ec66712d9206628e8c7d08a5205e51f8a5501e1204e47a813e85c7128c50989b51ab6192c07782e28e7b057c39e480f945a23b42c287bd8f2a24e22ddc7bd14550a860e48327054106b62dc8563035a16ea135c2c704d5202621b842c900f28fc1e48514897f12fc51a47ff947e21443d6460d82261ffc3064641859e1904617426d988209b23f9c43f0fe61ffe4ed8d648ee328643b884d6859f0b3c5308841129a128a3fec203041202da3fdca2d016e03042b785e90f19120e25b89d109051fde47481228e3b139426d871c8f7721e41c58dcc8f130d6401387ba8da328b45dd87a3094917fe50981c28be3150403687fc8b37151c4624597947227742cd442f912e06842ff4243885e090a285c4a314250c2e18586a089b7324450944659126142c23286d10b2d110e516858509b509b61368c4b1082190461784428a6b135c50c8c2f0a6a1e22151c5f10545055613681548fe73604494460d9b021832301c8cf0c051fb64678d6a8faf1f5c30142d199660b4238eccb312c10ac61588c88850b0a146444527850a322a005c2850015135e43f8c86859f0b3c26b447b859e149a03bc077011a11ea36ac6d503951bb62b8871c8a03) (q (ReplayFast.packedGroup 6 0xe922a9c8270385142e0e1850a87e318a41f8454b947e152c2b04505947e280c482856087db14141f6454b95ce156a2a4cdb7085a11e429588d3137a18d432185ae8a6f271c30e85f3094109c64e786fd0ea1006e00d88330ebd02ae519885101560f22100c47b059e149c074822313a620a421f820104e10fb621f8576821736dc2dc41038206042c1f645179466152439c85628a1b242440e4045828a0112261c27b0cbd10662e5841888f32a442c1442d9b5e15ea0f9ca2d0f2a15bc0f9861d094110563a3871881b330bc0748c7d01b21a52024ca090091048e47b83a902450e9608285fe86a70c9c1c683868137026c1a9436986d208fa09fc8f510a204fa1d1c057122107560ea8a32874305141e143338ade1e542a942b5974a128c63e82cf190a326c15a4051828a0af4028872a856b284c15a42e398fa0b8a176c2470e410b8e2728332856b2ef45168ba514560e541d082b485a30a14005427580ae170a014c029031109160ee80f082830ea421440a98af617042f780a90da504b61d1837e820b2e943688a2a817b31f42ba8c85188228c461784a301b100765188a2b003a1dec519401d817a041451f801d0d9d03be29b81ee817b28d4320851b020a007451d8a331b5e356c5d2847b18fa0a142ba8453197a274c5158a3f1462264c0ee8247046e199405e86ed177a0b4426182a30bc61054309811d0fce20d446a8c91147a39940788289046a366405382670fea38a425b846b0da6205441182e502ae30bc01a88431b4636dc6a382ed05c6145a05ec105147e00740ee8247051202f40828a3f003a07745198a3d048e0a24053848f1c522e9423d8c7d050a15d465e82a308a6274c2f180f11b32108411a825f04ca37643208daf1cca146c1d280dd08162ef416887f51c7a08ba05ec50f1469007651a8105147e28ac320874304aa00741638437146228cc51e83d10ef602f40f08153009e0914220842c817b04140ee8a3e803b28ac5188641146602d46a3850d177a1d0c51e877b020a356c63e8ba50aea321405e8d991922326c0a08275133e007421f801b106603bc4ec812c803b04145198a3114561dec32080b50a1a2ef413a8a3b147a1d0c6d78e3d017a36645d2847b18fa0a142ba84530016351c3008c851922326c0b084211bb2399428d8c41003a12942fe87f10ebe38a4117401d820a36bc63e8ba50aea321464d86410a360074714822e825b04b41ca401d98fa007450983950e121ecc23c42d198fa2e942ba8c851922326c6208a310cfe28aa13ac105146228ac519877b147628f43208743016a14345de8c91028202f46cc8ba508f631f4142857508a6002c6a386011bb2399428d8d5b1a9e35943fa8e2904e9050663e8ba50aea321464d847b050a114c515814105a20e84096450d946219844c9856f11ea116c33842759c7a36bc2f184210c2608bc1c58e511ca61c1413a881e840320dc417820089b7356c4e9899f0fea10fc24f88410f710cce26d82d086271b640f74105820a19045198a3b140a1bec3434105862628c4519854b0a1a28ac320824713ee27f451d89cf020a199432e8663046e1f0c3be41059462091c27b81051326273c31182cb0fca1fac41c877d0c8a08d413382890665188e518899310721df4311846a8d5728c44c9864d0821152e5158a310c82091c51989931476273c18988390db206643be8237046a1994133819b03de1c2c361816c87db28b40f785470c460fb2286ca3b0c8228c4519854b120a1a1c38086fd0a1a045a2a5ca330c8228ec4e786e10d9e152a33fc0d9094a127c1d0c5fd0d810c4e3208a3114560e8451d867f14061f9c47481990d960c4c137459f9c62167c378842b05661e841c2467f8cfe1cd451a467f946228ac3bd8a328c8b0f3c3a843a1946228ac1d0877b14650e865198a3114760e8451a871c85330a642fc40bd947e02f420346419472190451f81dd09220ce40538a3c8c8328ec51886410c8a28e4502884f059619844c98a73146a28cc54686aa8c8328cc32286410df628c43c988e9109627a43f386611326056c235870b0d7a07ba325cc7d003a1e2c509867f136916e6469887b1c62167c37886430b71190651c864b0c8228d2325c645147628e45028905146a0c5c42a87ad1465191639d8a39147e07740788a3c85c73104325864505c5192e6ad8c411462192c52b82e28e771cec51d8a3114660e864f4884b0fce264c4828a030f1a25ac332865d0cc61ea408b83a08f1b1b3c37085608eff210c40f89b5106620bc41143cb932624143f38a0312fe0f2a39dca31145628d439d877b14651dd61c682ad06fa0cdc223473b8e6a28e2355c905132625bc26987eb0fca17e41e783c90d56156239ac7350e4a0b0c11a84470a460cec069850e8e6b0e341bf82ad06fa0cdc223870310ca076421780d7082d1c761c682c702a61f8418b8417066e035c39585b08e2b28c44f88a2c8ce30f7c33846f19c7a18d236fc54f0a651b0e27e83ce8d3f0e941bf408189fa020232ac6ed177909fe123827e8c830b1c54643a187421eaa2f7cdaf0af636dc2c185c081b3324464d8a33093e036438e457588f619022a5ca3f13d220e42ad41bf8a961e32010c655146622bc5198655147e00841918a3a808b06fc02240219472008432a8a3f14661bac51d89d1147e1ac442a8750808b) (ReplayFast.packedGroup 6 0x6c117402d805a0d3c50840fd9326066452240e99402160a06cc32b01571f4c49a40a98f7e165a022ca3f0152281451d80a9147e011451c89cf10720cbc5194045815203640228661147e28ec482884f0c721f943f583fd0ab2249c5198281100d01165198c9101b2399407480ab147628fc0548513185e04145d2847b18fa0a145188c430bee114c64284a303860b8c0858d4705a20bac37d86871b3618e448285591c52247c72980450a7e37642728e3d0a1603f451582b5072a033c4ec40459462011451e410b947602a43338669100e28ca082ca3b147e02a40748905146a0e3415e83a9146627a437d853f12160e0a074c0d9147602a45158a33145a15bc51f89050df61dbc3ca85510ffe002425085590aae09ec2f289c70f9618e206cca35147602a451f81eb0c6d02ae51d871f015302a40a080ab003a1d32055c0e9028202ac06c8a35147628fc4e88993146627a437588af014619d428b8a3910aa214442983c9071a23ac499826f09fa19bc40d8ac10f8e220c0998a8881d31d3405440d99462051439880a9828228fc054883901b228ec00e8247139e1df42e340d9815222bc51940a9945602a43bd8a32815332f45d2847b177628ac51687a30096149c0828c2f01d2088c4e981411b360b8408580d90fea28e400e8c7d08ba002c17585e3084228fc0558a3d140628cc64881f71c5202a40a28a2d146a28ac163843702521a0c15683d30c7e0e8c21740a99cca36bc054410b9456042c3bd8a32821728ec7148a3f13a232f45d2847b177628ac51687a30096149c0828c2f01d2088c4e981411b3628c40a787f5146a356c22f88431b46002c17585e30842070c62180ab140637645198c910cea10243028d4708f210b471e85ef0aee064420c4105946628b451f8a2b1476041441c862b04e20da2082ccbd174a2eec5158a2d0f46012c23d85271032274c0a0800b05d6178c519877b03ea0fb42d78d9b0fea28fc0fb8c9118fa0e946218105021628e45158a330ef628c40a28a2d0aa227a447a8a3504fe077c0f5863f02b60dcc396866d03dd042e7328daf1c5202a60558a3f140637642168a3b0282356c65e852b01521c14325853d10861b4c6d1810a83ef1dec5188145145a23d431f872c815302ac51f8a031bb2050465e8e3d0152356c3bf8d651a8e353a0fac8af147e28ac3bd8a31048e27a451a8a39147624140e38855071a0a440fa85c682830504519412d857a0e240964141947628d41aa82bd1bb207dc51f89cf1072146c4f480ab197a2e9423d88af0dba31f40ef86fd050a129c617824704fe0b3c73282a308a6274c0a087b10eea36646d780bd0c06108430984d51456132c0cc4141997a2e9423d81f7115e31f414284a7185e0b3c22989d3054628d41aa8a3f139e27a441c86dd03be09fc73284010c660af46ec851b09d205044ac874d1b3202f43018daf0842184c26a8a3f107227a451583c489d31004515877a89ab00d46a887f30da615dc43d8db71b46351c28343c5932613fc27a816d0789129e0fb8a3f1072273c4f486dd08021c0437083f2880307dc51f89cf13d220e436e81df015628c412387b087db31f45188ba508f6310c2fb8c85020a154a1b4c19908350d5651f8a030155071e51f86eb038d07de51c8a3f015628d41c681f71406129a0fbc0ab147e280c5168a39146a0e3415e8a2b03ee1e6c1be82ad08521dd419b88f703b22194381872900ae10ba0fbc0ab147e28d451c8a03057a1dd45188051147e280c51c838d057a0764193837c83eb07dc0fa8354815702ac51f8a3b1072240451940fd8bc603f21a9c8d511d21f9c2bc88cc815728ec5198369015628d41f68a3f13d228e415e83a9005a1d6c2a58353029a045a1f6c74d00390ebe4bf850886d328fc05c86eb1465095e200868483d721542dc40ab945602ac3bd8a32815728fc51d8905145a23d45158a31048e051451989e906d228ac26a8a3b146a28e451f89051462177c2e08a33075e37646cd8cbd174a11ec5dd8a2d0f46012c2938c7d08a6274c1518c85188604142a986030842117c6a887f3027e27a43f68e65028a091c0418c2f1b5e38f442a80ab04ce08fc0ef84e907da32445d28bbb145628b43d1804b18fa321465e81050aa635440e18a39146a0e3442187831ab6095c0288ca70e0607ac2ed43ed9b4638a42a440ab945628cc1d78dd9145a154451f89e91cca241447a8e3d146a1ca439684fb079e02ac38384d30f7214f43278d471c521d7c1f643698b96152c27d856d03be0da21d7ca3f13d2241451688f510961f9c2b883af119a0c7c33d88d111ae14da2efca2b145a28fc51d8905087225fc2ef8a3b146628d45168a2b087228fc4828a3913d204fc1e785f91216212c18b45df89a6194c1e48a330b9728fc09f85f88b8328fc13f8a3303be27a42a5890b0b73212c18b44d5946628fc4f484d5147513463b985730ed50fde3f287eb0f2621d41fb801c8323394472987050321012e025857487e7264c32685fb07be134215fc2bf07e5053e65e81a882530f5409481d9029d0b9e65e8e511ca6251417389b519220e922d7cd5b0bbd167e518847b188617dc29a8cbd0351160e47986208a1728c4621850a8aef234c1818e290b3d117e51881c3188630bc65e845e8ac3353c6b2881f071628ea2adc0a309621b521d2cc431462))) (q (ReplayFast.packedGroup 6 0x241400d8a2d008a28d437d8a050a2615bc3ca8651001200d40a284fb1472091c19c849103ba020c02184c7089219ec33c81f3000a20ac286401d808a0e82005c00b008a28ac00d8a2d00c62e945dd87a31886129451e80810b3d002e51d8a3d008a00740318a2b003628b40408ba508f62eec3d1804b0a4e310c2528535044632f44e9800b00fa16bc0ee80f11472146c6cc87f50c3214ec6ec8e651ab606644ee8d47071615844218833105e117c35084390f02187c297870c810307740788a3b145a15bc32884fb0aa21e542ab80e914720b3437280cf0ee614ec47a819913ba08f411084c30cf20d3430b89fb0f8e1f0436c870d09820d1c1858095073e24cc4124063808a018c51e81dd01e1018e00d8105147600746ec8ba508f62eec5158a2d0f46012c2938c43094a14d41118a311ab638f451c8d990332108406883ed0d2a32f421c8333016a018c0e5862511c2351c4cf843f01010346515801b145a007451c8a3b1b3237645d2847b17761e8c02585271886129429a8223146238f40688cbd00c61fd404040d19456006c516801d147228ec28d8d991bb22e9423d8bbb0f46012c2938c43094a14d41118e651ab638f44e987f50c3236bc1c5884301020344714822e820b2e9423d8bbb145628b43d1804b0a4e310c2528535044628c4005807d00c5034651d8c7d003628f47288e5308260b9a040cdaf0a3628b473280cf06661e2c714822e80fb0bac2f1406b93a60a8c2f1406385c6070a00ec04503ba00740788a3c803b0114518801d141205141e1401d803628b4515857111de1f9c37f8a38803728cc00d8045146a029451d80450036053c19c8a35071a23ac0828081003a1bac4f484070596074451580631326028c26f8633046a1a2c349826111660f2435e81ef12b211aa031c045013a28c200ec081029e28d4022801b147a28ec00e874d080e0b241618a55092227a4165838d0672281437d80350286018c0a081f900fa1364303850f041e0de406880c5052e0a5416f82db0b9e17640358953043e1d3c0d6414f829e02041918a3a829f011400e809c82831ebc203411591d21af451987f703de1f242978516821712442238341014d04160f281e70f5e101a058c8d712fa1632040c01b008a28f40ee80f0805b28e44ee84ee803728ec022808103ba00b45198a39145602c451886ab1326041400d88390336273c189401b946600b405886ab010201140ee8a3113260414326897f147a042c5158a33005a02c43558081008a077451889931472041408a8dd90332146c5d2847b0aea149c0058cbd1b3228f451a83471076143c05383a91c52356c00e820310ea351c11b823b0fd61d141ff815301962ef47328c9110322f3c3b88c9b13a605840d4801a8217042c1a18345088d042e5158115146228e451a850f014e23dc1d484b70d72007451b89eb13c61e0408588db11b2095a00dc4210035045651c88d5023a20d407741059462193442b8267046903be0778a388163011404081dd05d9020651d8081145628cc51c80b5005a195c0cc87690eca02c45188045013902c61df84b107e2072a040ca331472020401a8a3a810328ec5158a390e8628cc05a802d008a28f451a81dd01620b1c0f0804f020a28c41fb8993010210d2058c045145628e451980b501620272082c2c707a20774130844b0e7a24c4134824281bb0f4415f40bd9472277441f8748816328c41fb884e806b20e448289cf140a2012016cdaf1472146c6cc8ba508f630bc167852701ba31f42298115197a274c1518a2b147a01140ee82470e4202f430184210c26310425183c3029a052c11a826504be099c00e8a310d9e39946488a33020a28ec71e8a3504aa0af4144802d113602c40538835023a1b2c1c48e29096e12344ff89f91196292420585bd04a20b545098d471a9e20a436982e50c62140415984f1061a39744de83011b6e368c2838035136a13fc38b85e70a31045651c8a3b033228cc0228a3d146a28ac05a874304f60274518801d13260af401681fb002e0f640a681cb08a213f42884105848e28ec51a8839139e064c04e86cf04f228c400e814b029a0af40168a030d9503760a08247008a07745158a390a76146c6d78ba508f630bc16785271466366451e8a35013a09545188c4113260374022809d1462264c12381dd145628e429d8a33146a20e437589d513d2281450189fd13ee08d44ac863303560a2428788f707521ae42358727126617144e6859881bb28ec4ee8d4701ba28e40cc8a31132601145158a33146a1b9405a87430cc215cc11e83f710ea055427e8a4d02160d1c287830511ee206c45a88810a2d037665e86cf04f208d44ac86330a3a39940a689d30512029c714820901ba20d446a852d023a232c08a80fd0c4e205206eca350a1e03740698bbd0b2a1ebc0824141848e01140ee8a2b147214ec28d8daf174a11ec61782cf0a4e28cc6cc8a35013a09545188c411326050451c8a330dd61a1c51d41419476066426880a31a8e32f43678279046a256428e8e65029a25bc4e9828905961fac1ef8755065617247148bbd06a60412094c19910e9042e51c834d13ba1b642458146820b2e9423d8c2f059e149c00583ff0fae1084132825f008a38f451e8a351bb2143c016804f0196356c205822f179e267c100401b9b5e20a430c8e3d0ac2) (q (ReplayFast.packedGroup 6 0x198412680b90032016c51c80bf14661e4c23580bb072600f436380510d36270c28782c311d6090403d80cb018228f410485aa817f28d402084cf146600640a9814d00b628e41c989c30f5e23ac51d81f9004228c44c986610f26066442788750ed213f413b866f0ec2168c19040bb9462264c5168611097901ee4f481350d71016e51a80210082133c1c788eb00b6093405c807b0b1e00f4363824101960214060407b946219844c98a2d03d6092c50680bb0b0206742be81690799016e2c780b90d6200845188041049a05341198a33146a0e3c01e805b0f5e1dec14f807b089d00662678021146201043308993049a110c474801914721d0c5198133023a051c076822d146900660208021099e00645048a310cc2264c0a9896f1475006651d8021146219844c984431466175400c824d017e1e4c3728a090146213c0d48a3505e200f41ba4041804228c412680410cca053c05c4041817201041a2834303ba150a020c041099e28cc05c824d004228c451a83930d8e270c28788eb00861e9411d87af03f2036c51c80fd025228ea07ec24d007a0e4c0448021026602e4518899309fa05b40da814701fa032c11685a30b1609da07eca31145a1dec09640db8f5e00f41c9805b03221dea020c041118600842678a31132605644b78a3a8083052401084cf146623a409981b3017228c44c9824d146a0e4c01e815901fa06ac08a889d147a048c1eb80db008228ec0ad81e70322120c0a0415b87b218ec24987af0611048e0108a311326133c51988e90266052407e8115113a048c1454115946206ac4748517022903f601084cf146623a40998159146a00f41c981490366048c05c8a31132609340ef86e909ba08ec0a880fd07b6036c51e80a70c7612dc0c88a3b1472213443a814102121fa207ec24d03be08ec51986e90042133c474813302b228d401e8393029206cc05c8a3108ee056c0c88a39030e189c07e8a3a82b709340ef823b0f4a28d401e839311d2008451981b3099e02e451889930a86124c3d78001019614bc51d80c109fa25bc51e8087117201dc153415982b602e20a4c0b904ce0d92091c0b9004228c4091824d0cca053a091c0211462264c05c824d032a133c0ac870f14661bac0f8868b026a0524235869303de1f1c0e881230a1e28d20f8c0b904ce0d920acc0b902a609340a74149817209340ca84cf14661bac0108a310292198c5188993145a116c3cd81b307921ab20a4c159004228b45188a330f3602e44c984cf026a1c3c0a4419588fa0a220acc0b9090905265188a2d09fe23d4337854702b214ca096c195045902e651a8a3b146628fc4f483930dd600845188993014624144e880b9029204b44fb89fd10aa21441e4826f07be23ac40584fd02660c2c40d88830ac507ae5188a2d0f321c5209cca3109fe264c3f38139100107962bf88cb0971078608e839313860dfc1a388f712f506ce5188993145a116c0d9414194720d3445c83290d1214e43c84103870a040c0a041b3945a1a3c0d984ff11920ec209cca2d09fe04e445d86da83a3212c3fb41c78bd60aa20dec43d0fdd06e64a1836083670c6451641ad8aa227a436b41158fd204520d4ca090cb20b143244161945a00f4126839d0a86058403d829f0fa203020caca3109fe264c3cd81950cde1a842a2860b03e104ce518899308d62b04099419180f60a7c06180c0830f23a45114161849a00f41928542812b02544a141559462264c0aa4041808208e2085ca3f03ba058419f810a827328b4477813882c328fc24881dd014d056e0ee852882ab15d41368655174d053e0ee8236829328fc4f481c6825b28fc37a88530acd044e08c890c820738a438d40a9815228e202ac46314610146164837c808b0424081401b94120b340dc8676800b28cc002801b14561dea002ca35000a011451e83d11462112c0a44005947628d40898045000a0ce41c6869d00aa241400d8a2d00a21e6c0228a2b0ae215444f4884b11da06c43da83b3108a1a34313821b134e061c22283c680a328d402280051462044c19c838d0d3a011451e81130672015451a800513d2006c516855105760e34515857110960af40288247028a050c0e487e304ce0e1c08b82ee800b28ac00d877b0009044e51d81131456006c3bd4113947201545188035008a07742e3824680ab28f402282451456006c02a877a820b267c21f86d305ca18c408282b309e2044c4de88d3060237646db8a09015a32f4529405582aa28c40a2801b145a154402283c3029e006c5168045147a28d4515856f146201440a1834f03ba029c2468255028a11543ca850f025a18bc47b83a704ba087402a81bd063a10ec23481b307d20fbc23f4155946228ec51a814f1456006c0288045147a28e40a28835028607741a780a7096e1b641e18835145a23b446a8571097602d411286250955053e00d8a2b0ef628f40a78a31008a28d4404414f9456006c3bd80048283397c30641139cba1832082ce650a0103a6732842a81a3044c2bd40cf8226184a058c267034e09d204ac7ef0ab5020e1ec883081030a6451f407d8c8a28fa031c9f90161012e502873080871e4c319401d8cb628b2005c00f085d002600882a4800b28c40058005003a006c5168a2b04e627a43758a050ade19442ce84fb10a20d5c51d4005801628c400e8a2b1476) (ReplayFast.packedGroup 6 0xd3c0d18163146901965198a2d147a0f4447a855107ca16fc25b897b08b2166c44681ef0c4a05cc0cc8a2d1466154422c81c10ca213ec0e5855509ae219c3238215031610542af816b083d00c6003800500ca1164519880f00621ef447b813d1469019600281dd14620abc00281531462019435d86cd0a8228d2032c007145a27b4024c00503ba09240038a2d04ce00bc4988a30807700ec5188a35101228f201dc00714661dea017c2670f320d92003c005003209240ee804900ce001c01d809c800f012400382cb0e21001e0248a3b005e001c03281dd013a28c4157869713261314044896e80cf28e40108491071e0214131835900ba026424e8a3480cb1ddc51a403b805e012451d8007146a1ddc26781dd14620abc365899309ee022416e4007800e28c404e400780ca001c3138a32800f00bc0ee82af0092133c51d899312de022404e85b3030202a4246848f096e28d41c98249005e28ec0248777013a01ac2ae80e512fe2b944ca822b021a04240bb8a2f0306119c0c785a5040a07f403382970182127400382f505e603ac3d7832d03c600ec524825b018628f424d82b6815328f421289b1014d0226133875d06c901ae267899302120774157897107b6241c4848a3311d6255c313866f0b6613f40c081cb0a9e0d7a032ca35009201ac2878089147a019447f8049146a01ac4e182c310c902260248393049201e40f180c5018200f2032c049146a01ac4e1802f03ba0abc3bb84cf1476264c044839300a2143c11880d303c618ec3d781fb00ca0cac27e851111f1022651a804900d6143c4e182c303ba0d9406981e3088d01ae017801903ba0abc0248a350eee133c51d899312de356c1c98d471b5e11cc714824918fa282450188c3117232f422c83651882097c1328a3319220ac451e811d02aa029c122882301de114c34c806b091e12346cc8e3d0582274c18d83310ebe0412017c02f1469013e2478397049d00be1248393058e00bc51981dd009207145188a3d07a211dc135868112ae1934027804914760714518826b0795013e122804f147100be0a9803d086e06342f880e5005d0126024834506862192027ca311326055c20886b4809301241a2800f147a18ec47c8a35072602a41a28049001e28f431d8a3311fe099412f8615067228e40ee804f025623fc1308a310c2a28d433083930152099c04488f706fe23a2044c0890555013e2eb803d04aa28ec21d80350cd604945248787009e1d0a044c3450092003c51e863b11fe09845188615146a19841c980a903f628cc132825f067228e41a381dd0d761adc1a681b71326078435c87c90a220a0c4f485bf09fa2044401866b091e072c1b58a3b092e0194406869f088210cc04440a981520af451a40a9867228e451d83470c2a012451e8345001e18ec165837100ca0b1c51a4065803207740fd88ff04c228c451982670492213c157899308d606643b28769015223e409580650a22109427e81cb01b2135c013812f042902a60fd854f039613f428888f880930d1402487af146901261a788ff146a18541c980330e82031c06b878700920dfa051ca3f13d20fe204aca3f13d21aa2044c165001e004c12c406d80da2792038ca2d0aa201c425a407b945a15440988111024e13cc28f80718e5206e2020c06d0081014e537863501d2040c159404d803207643db404180e2082a01bca3d08960f543fc402d90ee1fea014c253006e00a43c3402194720e3c150401b9462264c0cc84bc800f097c0034019947a006451a804101ba014c0108a310cc228ec05c8019146a010406e824d072600b419c8a39007a02240108a3100a613845198343068a219403d80a3020e13cc04a804d0e6e0f0400d80cd0459025651a82bd012a0dfc3e288f70155028e19c8a39059a28ec0518a3501ba0af41a3834d015221d40e084f906ce025205cca2d0e6e282436540ab845a250c19a40959476198450486ca805b28cc04a802d14710296516858507b90256029801900822a640108a3114661754372824d146a00f4052822d062a28ec51684bb036219f4270809480f7008451880530f2628ca029c04103ba014a016ca3500320084518802d0eee258a029ca3300f60104126802114620a24021802d00a628ea016ca3b13ba00641268021146228d41c9803d057a1ddc34e8089070e28b40d88835037a23dc21e855110ea12c405e802d01fe02a42f088bb10fa0ecc51a822b06220bf417b8297132a05fa03dc07b1472042c51e4053946600640208a99067200845188a35007a0af40528759145a06c447b8551147a037415d816103ce0eac432812100a60c1c0f28995012d01ee020824d032a28cc51d801906461a741c98a348083006451f858714661bac3a889d1147500660108a31008213840108a31008228cc3c980b900320d0c1a28865067228e41a386611326093403d82cb095e1f9c3f287eb06fe28d447b81e101561aac27b846d0b8a18a436683df10da02d4103809e815728cc0108a31132612f4372824d0d6610c40a380ab01da08b203dc0b9008200640108a33017628c44c987930cc211ac19c8a39068e01ec4ee8a3a80f7093451a8393147200f4044834d0652113451d87c1028e03b42d4878680b728b45188661132607ac39781c1032e067200cc021146201042708a35004228c44c984cf0082)))) (q (q (ReplayFast.packedGroup 6 0x15bc3b487670afa070425888a109a626542ae8045028a24fc01d4049806a00745198a3b000606641b5802f000e28b42a88795000a23d400d8a3103ba1ef40e6805700720d3c0248a3d000e28b45198551000a23d400e863b0089012623b83e480771ebc3394039859200cc0ae8592806b00745198007145a15443ca88f501c60384079810f05d100be51e801b1462050a00dc01b146500ae12484ed016d006e002801d000e28b451a88f5003628b42a88044803728f451a801d000e28b400288f50aa212cc01b8035096e0e4c0ee82af1476000c124803d007612c40158007000a0074516802f146a23d401a84b70aa212cc0ee8a3b000600e400d8145028623fc3d781a70eda020c1a7835108ee20d4052402b8056189431380490006001c51d801d0286006a024c049000e28b447a801d0062077416582c9057a1ebc0cf805a8093072c00087bf10ca20b447f88470d8a02c2022c07907260924516803d064203042f486e6807715442be86f9016a135c05b4037800600141a388350656270c0fd87ae8057000c0038005003a28b40178a35072623d401e8037069a00d424884b70aa228ec124888b036e113444e87cd052e00ac01d814d02a221943d7863b069e0a3201dca35000a28ec00e8003000e23fc00d81a5034e020c1fd403992fe186c2c885dd06d605ca01bca2d09e61ca419a85f50f0d00d651e8005000e00740018a3b006a28d40ee80a706860d1401b83d90c761ebc432876d11fe069c00d4037803a000c51d8035000a07740538347000e28b447a8551096600bc2df8037033228b42a8873306d60f9201bca330202022a00ec01d147500a65188993145a23d42668714803b001412481dd0512001c22c801d14620d941338a2d005200e4003800503ba11641b28267003a09241448029000600dc30a89950aba013c51a8393057a1a74351838705ee20d406f803b010e01e403b88648077001400c82190726077412480c1113e01d448b4039807212b42b8869d072628d201cc007000a0774001845906ca099c00e8249051200dc0108a31055e28b401c883500760f6c48282b908fe28dc44e8a33083a1544313840f0b6e169c2f2818100c6212402a403b806200140ee845914620abc01c8999132500e6002836504920774144800708b2099c00e80290d3a0e4c51a4029945a23d40144037925e23541cc869d005328c41578a2d132613fc26780450cdd007600281dd003a0d0c1a28542804f154420e891d1115007651a8021000a00640ee845914620abc1b282670c2a000c1248007145a0e4c0138039070e0df447b80df0f4a027c01e863d02a208b412a8037147601fc00e8075014200a4237803b023605ec41c89cf090e04e201dc0a7147900a603f803d091a0814524843b031200a40e780af03ae0a3c17f401d810e001422c8a3107260df451e897f070e23dc1b28267000607740038a2d0c760724000803b120a242423f8757113a28cc41a86af0aa21074298801d00ee0fac10d8216807700c44bf8390807300141c98615058600da013c0050726185401382c3006f00f431e8864804f00141b28393070e037c47b837d1476008401881dd08b228c415782670c2a000c1248007013e00f431e886504aa07fc0138087072628b441c8a03139e241409c821905f60bdc24a8995116e25b2013c0a71479008600280190c2a092424c838f010a009c0ee8003000e28b40108a3d01e21afa013c0b702f10086002838f0672077422c8a31055e0d941338007145a252454c8381059623dc206899309fe151c3374003800a00640ee824914720ce4248838f010a098c010835900ba02640eb8003018200e451a4003800a00641248a3904c607742488339071e02141ac805d004202640eb80fb004e001c51685e90006023401b803b097628ca01dc007000a28e41c780190492021413181dd09220ce41ac805d004202640eb80270c2a1164518840f06f2148c4324037800a006451c83390042126451d808d00d20e3c248808506b202640ee824900ba00c4003894915320e0416580370d2200ec1dd83b9053a024414d86e3011e078a01dc3b501be0d9447f8a05109e05145184037954203541f083b506de0f8a001c0050032092451c826303ba124419c838f010a0d6402e80210132075c07c80fb000608440598007091200ec51c80050032077419c8007145a0e3c1248263092202141ac805d004202640eb80270bd215c401b8a31005e1f7201dca99070203541da83b704520c3c1b684610e8e089a01bc005000e116425d8a328063001400c81dd049200ec0188a39067212441c78211010a098c410802100be1e22018c06500ce001c0ee8049006200dc5188a2d11ea13fc5198551147a0f4423b870709920fd40f7406780ca001c51688f5006e28c427f8031009200ec00281dd06860d1c1a287cf0c2a28cc2a8868f12f61d9c035834d0a42019a035ca331462189c20f81810b85019e51688f5146213fc03381ef027604dc2a38a350ad2250c01e878680cf28b45188993055e25da032ca33000e001401b8a310d1e1d8c2424037800a28f41e88037068e1a0434d8a34806f28ec00280191466001c5168a3d07a223d42a8824903ba24c40af8031009200dc0038a2d000a28cc51d84590ec6194427d819906d500de1f2889d08ee01943e68037084e) (q (ReplayFast.packedGroup 6 0x20b400e8031007628cc21480c90ef5007626e80048037018c3bc8005016228d400d84b703da00d43168a3280370014129818b007202141ce803d009a115c01f8a33066e1c942a6805d082e20b4063877a801f000c0058779000e001451c8a35073a00f419d8337001e006c3bc80451465006e01881d90e4a28cc3c2804b016e20b43798a2d00ae099c2f6400f8016001c0018779000a003c00e80451465003e00380031472002c3bc8a35001e0114519400f945a001401a8253010a0e7401e823f0056099c51987850942028c2b6856b0101002e0028a35147202141ce803d00ba002c0018a33000a28ec031801f000e077c51a8a3b147202141ce803d03b607643928093069628b43a9800f01ee0d2c0558057004a0b4c0eb898d00c201fc2b2400f905a0a4c01082fc8017000c51980ab0162001451a801f000e094c51c8085073a00d400d800d001e01043d7800b012600940eb8059010e022a00dc00504a628e40428a35073a00f40608a330046001c00280b1000600d45198a351476018c1298a39010a0e7401e84d906f2011c0168a39000a13641bc8a35007a0e741298085000e099c06187fb003500b611f8095096e00dc3a5802c80830014129803d0181008e0028253146a001c00180351476018c0488095046d0086431835a803f02c408d8023003e000c003800504a628e40428a35007a28cc05580411476001451a803d147202141ce82530042030408d8003000e018c0c5809900e60084326874d146101ce26980350076002420b85b10e4a031c2c940418fbe21b451d899500da01042ec806303be12dc51886dd06c600e400d877903b21b8a010ca39146a001c0018a3302360014129803d0042025c0dd886d0f0a28b451d8063000a28e4042839d0056028c31f807301ea027c01d83ae813f018c00280f503f60ebc19380350e4a270a04bca39146a28cc002808514621dec2dd4073945a132c0df841a8073198404f4021946a28e40108007146a28e40028713145a18fc1d18038804328c43bd8712800f28e4003802100e605145188097059628ec4274097800a02c451c8007146a12441298085073a00f419c835901820774037845710c605ec04b400780e6029c51d8006814f05340a88073028a28c40a58005147228d41938a3b00c614944e14073828a28c40028a39010a28d41ce803d0006168401d85bb00ba05440a687db064e0b0c3d787250b1e01cc3778379018a099c2064093946a28e414a835d09c5023e45388f5014d005600a873e8107076400c80ba800f054c0034037810600dc51f408b892202b202ec249018101162d0804480ab000c047404f83b61652000ca3b000a0cdc51c834311ba013c0558093000202e404582f900761b7403e81df049208ec51a83930e6e02dc04487eb1165013e19b8a39017200141a18093145a28ec02788971126237405f805504921544055800100be017436e807d0efa01943d3823b12a628c413384f911ea12d406586270342170a065ca31112a225c1a681c71316047a05fc33714720d0c05c8901147502f63cd86a70c7d015619b8a3906860e6c0558055147502ee123811281730d1c3bc40b791ee22fc1bf40b58f9e244a059c15309b9006600c800481630064002405580aa28fa027c04f147d02be41c8a3e806b00d451f40ad84fa28fa055c9e9147d02a62028a3e814f06b451f40a587e628fa025c04b147d028e09f8a3e8143075451f409f8c7228fa04ec813147d02662898a3e812312a451f408f8dc228fa046c4e7147d022e0c98a3e8113066c51f4087822e28fa041c9f3147d01fe2818a3e80ef1ec451f4075880628fa035c3cf147d01a65748a3e80cf1bf451f40658e0228fa031c905147d017e4fb8a3e80bb27f451f405b815a36bc28d896880ab273c50289050b11013e4f48521004d01260018a3f1096054c0018a3f146627a408b85051475011651f8905014500a60148a34806b28144894029800a00d40018a3f140a00a40ec87a4805300d40018a3f140a00141c982490032315c62a8049006a01140018a3f140a00141c980290e4a28cc3ed837f0e2623dc0a884170e82099c06b81ae805300d40228003147e281400283930492244c3d3823b1462099c157803d0eea11d40a882cb0f5e0af419385230052034c2c740499472012402787250f5e1e9c03c8a31007a05c4060821500be0ef40cd8a32809f28e40248003147e20e401a8a0513fa27dc00282490032315c62a804f107217343be404f8f4e28c4364837b007a05c40ba804f18ae315425b89a31342217410988690779013e226829709d501260018a3f107200d45028005049208dc273877c808b00d45018003147d00ee5018a3e806b28ec0018035147e20e44808a32806f251c04c86a4806307740188a3e806b28f451c8037000600d201bc245147d00d601a8a3b146600dc25b89050c5900de5198a3b006a14540188c55048e001400c8a39010a08340b889128063077c018854a806b28ec00281c31462000c51f890510a621441378a351472212c19e81c3146214944e1403193d228ca017c84b147d007612483768037003400a85b4800f0514518814b0d95000e51a801d000a001c51688f51466154401a8003006e0112001c035005e001c5168a330aa2001447a8393003628c451d801d000600c412481990092) (ReplayFast.packedGroup 5 0x28ea004c02d146600240268a3a801300140168249146601cc01c81df006e008451d4003801200b403f807d007628d40008053000a01fc027807d007628d400f802f132a11c400080150492006401e839301ca12fc65e8c7d000631041588029185e0a1c37b881913a60a8c6a387d70e6e356c4cf800b12a2253c64886991bb228c471e8993001228cc0ed80790676010c0738d9908d6276426d849f00361c8c0074015800a0e4c3718051002a143c06986ee80a7111c02d877c801f234c007830300a500060028a3300020b0c4e1402f809e000c5188009000a264c016802f055e016c3be402f805a28cc03a87eb0fca01840108a3a803f0014027807f003e00bc0018a31001200b451980730d5628d41c9805d12fe28ea02ec06b05961fac3f2805d016e00d41ef860f0d7101760168a3300460174518864d0d56264c039805900ee153c4498895069a158c14188570c4e05bc0c2817d0f3a074c23285ad00d501fe5198009005a013451d4077805a28cc03986de8007013c5198003000a0984004802d049228cc039823b03be00dc0108a3a809f00240168a3300e628ec010803700a9005e0028007147200741248a3303be0094020823b001a005a020c00503be009405a4017800e28e400e8005010a0c9c0e4858f01a6013a009c0050026005c0ec80b48067001451c839d010a001c12480328013001451c8085000e092451a839d058e01042148033000a001c51c8009058e0ab43e785d1147628cc01680448067059c01986088083001c024402d805a01dc51c402d805a01dc003402d808200b418b8a348007000c51d401d800a004400b82d70fb5000e001801c80eb000c03a407d8006168201dc003007501de00180ae808b000c0224073800602aa029c00300a501ae00180a880d3000c047406780060292032c0030145018e00180a080c3000c03e405f8006027202ec0030845016e001808c80b3000c044404d80062402025c003010d011e00187d48083000c3bc403f80060c7a01cc00300ed00de00186dc806b000c035402f800601a2016c003005d00ae0018066804b000c1cd402380060192010c00311b9007e001805e801f003c51c401d800e168403188dd0129006e28d8a96801736bc005400f9b32016a005c0cf01a2146c1d640079472001c001800b1476003c518801d016228e400380030016001400f8a3b001e28c400d81fd03d204641298085146a0e7419d87af064e01043a08059004a075c14a809b09c5007651d8779000a02c40428a35073a00742d0884f00720b2c17a83490062083a00ec005146a00f4042839d04a603043c2877914760cdc19d80830f5e))) (q (ReplayFast.packedGroup 4 0x9bc08f816d00d100060028003145a28cc05e80730aa20004006801100821c1c03182d9001e00040068011146601040018a2d017a01cc2a8870705b2002c0028107000228cc00680110082000c51680bd00e6154438382d9001228e41c7892100e2015c0b18a34801728c40058a39147600b45198073004200da007c00f071e00145198003145a02f40068011008201cc2a882d9005a28e41f285211241003e0018a2d146615440168073004e24841f3400b800a041c0018a2d146602f41c7892100f50026519800d0022010451d802d146601cc01080368003012400280090016000451a400b8e0602ca004ca33005a011451d4003800a000c01680190492002451c8085001e00ec005806f006228ea007c009000e00b45198073001e12dc01b80250026005a007c005001228e400c8085000609240378009000e28e400e870303b607642e98429006628d2005c02d146601cc25b803f1475002651d80050032000c005811b001228c44c9802d049228cc0398021008e011401b81df0056008c02a804b0f4a0abc1ef807502a228d44ca855d000206240e4807900d9002e51a800b001228c451986ab001e038400a80050726000c115802d146601cc16380b70d7100560338a3a801f00b451980731476008401b81990069002e0168a33009a) (q (ReplayFast.packedGroup 1 0xdc0108a3a800700140008007000628b401682491466077c015802300ca017c02c893d001200e40268a3a8013001c0018a2d146628c43cd84811326) (ReplayFast.packedGroup 0 0x1000e28cc039802d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x84000809000000000000000000004000010084000000860200004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x84000809000000000000000000004000010084000000860200004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x84000809000000000000000000004000010084000000860200004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 45, 53, 54, 59, 86, 91, 100, 122, 204, 207, 215, 230, 235] 0x84000809000000000000000000004000010084000000860200004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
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
    exact (j9.mp hpred)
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
    exact (j7.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
