import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xea1a432845) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ae27c4c897) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee35c63857)) (.fork (leaf 0xfa1d439865) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1da2b45582d) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1de3446788f)) (.fork (leaf 0xe21b435865) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xda13425845) (leaf 0x19222424809)) (.fork (leaf 0x1422744c821) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xc7d8830e)) (leaf 0x1ee2fc5b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ae31c61847)) (.fork (leaf 0xf21a433865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ba2844e895) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb7d68236)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a233448851)) (.fork (leaf 0x1021c436851) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb215c2a853)) (.fork (leaf 0x10d1a7) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1da3ac728ad)) (.fork (leaf 0x11518f) (leaf 0x13be70280))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x124818)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19a31461845)) (.fork (leaf 0xee1a433827) (leaf 0x129822))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17627c4e89b) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235464859)) (.fork (leaf 0xf21dc39867) (leaf 0x1378be))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1da3ac728e3)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21bc35867) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x620bc1682b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d638c658ab)) (.fork (leaf 0x19e27c4888f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x122814)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d63346584b)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x6d05a)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da39471865)) (.fork (leaf 0x18622c41803) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xc0d7a2f2)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61ec39863) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1da3345688d)) (.fork (leaf 0x1762b4558a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1de3ac678af)) (.fork (leaf 0x1a625c49883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xce19431843) (leaf 0xdd5b324a)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c631461883)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1422644b889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf21d432835) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ea3946a8c5)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1be33c6384f)) (.fork (leaf 0xe21b43282d) (leaf 0x130830))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1c629451883) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1181e9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xcbd9031e)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d236464889)) (.fork (leaf 0xf21a433829) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd212423809) (leaf 0x4f01e)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x125643484))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xbcd722e2)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e635c69893)) (.fork (leaf 0xea1cc31833) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xde1ac33863)) (.fork (leaf 0x1d22a452889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1da394668ad)) (.fork (leaf 0x16228448889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x12589a)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ca33462845)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1422744d88d) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x11a804)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c234467851)) (.fork (leaf 0xfe1bc3382f) (leaf 0x106605262))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xea1942a845)) (.fork (leaf 0x1ca2b452825) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19e27c4780f) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x123816)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61bc3584b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4e899) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ea394628a5)) (.fork (leaf 0x19226444809) (leaf 0x12d653278))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xc4581300)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1b235c63857)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe615429813) (leaf 0x14227c4e89b)) (.fork (leaf 0x1762bc5588b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x16a2744c895) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe05b9370)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023045c8a1)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xea1cc32835) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x17e2ec5b8b3)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1be33c6584f)) (.fork (leaf 0xfa1b43582d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xba14426845) (leaf 0xde13c1780f)) (.fork (leaf 0x1c22844e821) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23a472869)) (.fork (leaf 0x19a2b44688b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc9d8c240)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b232462889)) (.fork (leaf 0xe21a433849) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x5)) (.fork (leaf 0x17a2744a88d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021f43d86d) (leaf 0x13a844))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb9d6c236)) (leaf 0x1101b1)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722a453889) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1a224447889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xd8daa248)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 2 6 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 11 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x19a32462845)) (.fork (leaf 0xee19c31827) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1762744d81b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1dc39857) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xb1d5c2b6)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233c66851)) (.fork (leaf 0xde1ac3384f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1722d41c835)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13e23c4580f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x10615d) (leaf 0xd1d9c244)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61b43584b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x610a212422843084)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1da3a4728a5)) (.fork (leaf 0x13224444809) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xc2d7e23c)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61cc31833) (leaf 0x110619268))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762b45582b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x114a27)) (.fork (leaf 0x1aa2644a893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd619431823) (leaf 0xdf5b724c)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xee1bc34867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b22844c889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1d42a835) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de3ac678cb)) (leaf 0x1de2fc588af)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1de33c4784f)) (.fork (leaf 0xda1942682d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xda19416825)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1da3ac5586b)) (.fork (leaf 0x10e18d) (leaf 0x13f84e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xcdd94242)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x19e3346588b)) (.fork (leaf 0xf21a432849) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb214424809) (leaf 0x5d03a)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e63ac71863)) (.fork (leaf 0x2022043c841) (leaf 0x13b846))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x11d88a)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea35462855)) (.fork (leaf 0xee1cc31833) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023f44087d)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1e23bc758cf)) (.fork (leaf 0x12e25449883) (leaf 0x1428d4))) (.fork (.fork (leaf 0x10218428821) (leaf 0xdc5b124a)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x19e324638c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ba2744d895) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xb5d64234)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1de1bc2782f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xba16c2684b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1e23b4758cd)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1be17c2d857) (leaf 0xd55a3246)) (leaf 0x3703e0600b916c2a04c038))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1de344678c7)) (.fork (leaf 0x1d61ec3584b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4e821) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15623c45883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xc658523e)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee35c69857)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13583a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2744a815) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xe25bd24e)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 111] (by decide)),(inc h 10 5 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1141bf)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16e27c4b893) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1d439835) (leaf 0x114621440))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1da2f4568a5) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a233c4784f)) (.fork (leaf 0xda1ac3284d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14227448821) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15a2744688b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x120810)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d232463889)) (.fork (leaf 0xd219c32829) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x102a03) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb8d6a236)) (leaf 0x360300588ae1582a048030)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbe16c2b853)) (.fork (leaf 0x15229c52889) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x14224447889) (leaf 0x141852))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xd7da8248)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 2 4 (by decide))⟩,(low h 88 [87, 86, 84, 96, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1aa334648c5)) (.fork (leaf 0xee1bc33863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762744d893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b23544c859)) (.fork (leaf 0xf21dc33857) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xb0d5a2b2)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e2344678cd)) (.fork (leaf 0xe21bc3382f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d638c5586b)) (.fork (leaf 0x15e27c4788b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xd0d9a244)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d61ec3686b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x79072)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ca38c52865)) (.fork (leaf 0x18624c41803) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x11e80c)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61ec39853) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x17a2d44e895)) (.fork (leaf 0x1762b45588b) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de3ac5786f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x12681c)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c632c61883)) (.fork (leaf 0xd219c31847) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1b22644a889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1d432855) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1a233c668cb)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1de37c6788f)) (.fork (leaf 0xfa1b43284d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x14227c1081f)) (.fork (leaf 0x1c62ac51883) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1da3ac718ab)) (.fork (leaf 0x19a2744680d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x121892)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19e334658c3)) (.fork (leaf 0x1d21a433849) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb212422809) (leaf 0x5702e)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e63ac718c3)) (.fork (leaf 0x2022043c871) (leaf 0x126645274))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xbdd742e6)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1aa34c62855)) (.fork (leaf 0xf61dc39833) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023c440871)) (.fork (leaf 0x1d22c454889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1da3945686d)) (.fork (leaf 0x1a22c448889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xdbdb024a)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x105145) (leaf 0x1ee35c5b877)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021e43a869) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xb4d62234)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e234467851)) (.fork (leaf 0x1de1bc3384f) (leaf 0x107607262))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xee19c2b847)) (.fork (leaf 0x10f1a5) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xd45a1246)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf61ac3182b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x12620c09803)) (.fork (leaf 0x1822844f89d) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x11e23445883) (leaf 0x13d84a))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x11f80e)) (leaf 0x1722dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762bc5582b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e638c69873)) (.fork (leaf 0x1aa2d44c895) (leaf 0x145683286))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12781e)) (leaf 0x17e2ec5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x18e31461883)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16e27c4b817) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b235c6a899)) (.fork (leaf 0xea1cc2a835) (leaf 0x115623444))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ba354668c5)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1de33c6584f)) (.fork (leaf 0x1da1b43584d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xbe15c0f817)) (.fork (leaf 0x15629451883) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239454869)) (.fork (leaf 0x19a2744888d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xcad8e240)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b234464889)) (.fork (leaf 0x1d21c434867) (leaf 0x12c828))) (.fork (.fork (leaf 0xa212423809) (leaf 0x7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021f43685d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xbbd702de)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e635469853)) (.fork (leaf 0xf61d439833) (leaf 0x133836))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd219c32863)) (.fork (leaf 0x1622a452889) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16224446889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xd9dac248)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 11 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ca354668c5)) (.fork (leaf 0xee1bc33847) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17627c4d88b) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ee1dc39867) (leaf 0x138840))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xb2d5e2ba)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a233c64851)) (.fork (leaf 0xde1ac2782f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xba15426845)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xd259d338)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61bc35863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x640a813024043084)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ea3b472865)) (.fork (leaf 0x19224444809) (leaf 0x12c651278))) (.fork (.fork (leaf 0x105159) (leaf 0xc357f2fc)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be3646b857)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762bc558a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1aa2744a893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe619431823) (leaf 0xdfdb824c)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 0 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 2 (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1aa334628c3)) (.fork (leaf 0xde1a433827) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13e2744d893) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ea1d432855) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ea3cc6a8d3)) (leaf 0x1de2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1b42682d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xea1941a825)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1de3ac658ab)) (.fork (leaf 0x19e2444788b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xced96242)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1d6334658c3)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd216424809) (leaf 0x6704e)) (.fork (leaf 0x17e2844f88f) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d2394718c5)) (.fork (leaf 0x12622c41803) (leaf 0x128649276))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xbfd782ee)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61cc31853) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x15e2b45588b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16625449883) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdcdb224a)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x10ea1b)) (.fork (leaf 0x1422744a88d) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb6d66234)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c234466851)) (.fork (leaf 0x1021c437869) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf61ac2d84b)) (.fork (leaf 0x16e2bc53827) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x11018f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xd5da4346)) (leaf 0x1171b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1322240c809)) (.fork (leaf 0x1822844e899) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19626c45883) (leaf 0x13065927a))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xc758723e)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be35c63857)) (.fork (leaf 0xf21d439855) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1d62ec5588b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ae2644b893) (leaf 0x146685286))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe2dbe37a)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 10 6 (by decide))⟩,(bitC h 27 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xd219422825) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfa1d439855) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1da2c45682d) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1de3446784f)) (.fork (leaf 0xe21b43582d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xda1341680d)) (.fork (leaf 0x1c22844e891) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e23a472869)) (.fork (leaf 0x13a2444688b) (leaf 0x13e84c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xc8589310)) (leaf 0x1ee2dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x19231c62889)) (.fork (leaf 0xd219c32849) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023fc778bf)) (.fork (leaf 0x17a2844e88d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1fe37c6789f)) (.fork (leaf 0xf61cc3585b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb8569236)) (leaf 0x3603c0600b115c2a048030)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c434851) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xba16c2a853)) (.fork (leaf 0x1161a7) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x12223c46889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x124898)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 2 3 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ca354628c3)) (.fork (leaf 0xd219c23827) (leaf 0x1298a2))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13e2744d81b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23646a859)) (.fork (leaf 0xf21dc39857) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ea3cc728e3)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21bc3384f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1622b41882d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1d638c6586b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x122894)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61b435863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x72064)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea39471865)) (.fork (leaf 0x14624c41803) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xc157b2f4)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf61cc29833) (leaf 0x134838))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1a626c49883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xce19431823) (leaf 0xdd5b3364)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a632c61883)) (.fork (leaf 0xde1a433863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1422644a889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1c23646b899)) (.fork (leaf 0xf21d42a835) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1be35c678c7)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1de33c6388f)) (.fork (leaf 0xe21b42682d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15629c51883) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1de3b47586b)) (.fork (leaf 0x15a2744680d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x121812)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21e434867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xa212422809) (leaf 0x5602c)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1e6394718a3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xbd5732e4)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235469855)) (.fork (leaf 0x1e61d439863) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc214427811) (leaf 0xee1cc33863)) (.fork (leaf 0x1722c454889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1da3946686d)) (.fork (leaf 0x1a228448889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xdb5af24a)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ca35462845)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2844e89b) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3746689d)) (.fork (leaf 0x106a0b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xb4561234)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e234467891)) (.fork (leaf 0xde19c2782f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xde19c27847)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19e2bc4780f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x123896)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61bc3582b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x11620c05803)) (.fork (leaf 0x14227c4e891) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ea39462865)) (.fork (leaf 0x1922a444809) (leaf 0x12de54278))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xc4d82302)) (leaf 0x17e2e45b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3646b897)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1aa2744c895) (leaf 0x144e82502))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe0dba24c)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x390360680ca18822024) (leaf 0x128820))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ea1d439865) (leaf 0x11562326a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1ee3cc5b8b3)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1de33c6588f)) (.fork (leaf 0xda1ac2682d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xda14426845) (leaf 0xea1541a815)) (.fork (leaf 0x14e29451883) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239464869)) (.fork (leaf 0x15a2744888d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d232462889)) (.fork (leaf 0xe21a433829) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x85)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1021f43d85d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xba56d236)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1e635469893)) (.fork (leaf 0xf61d439863) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x20238440861)) (.fork (leaf 0x1d22a453889) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14224446889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xd95ab248)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 11 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ca354648c5)) (.fork (leaf 0xce18c23827) (leaf 0xeadce252))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17627c4d893) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xee1cc33857) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xb255d2b8)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c2344678c9)) (.fork (leaf 0xde1ac3382f) (leaf 0x105603262))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x20230440841)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xd1d9c336)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61b43582b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2402803004003004)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x15224444809) (leaf 0x12be50278))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xc357f23c)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b235c69857)) (.fork (leaf 0x1e61cc29833) (leaf 0x110619430))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1d62b45588b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023c4748b1)) (.fork (leaf 0x16a2744a893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe619431843) (leaf 0xdf5b736c)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 0 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ca324628c3)) (.fork (leaf 0xde1a433847) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1b22e44c889) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23646b859)) (.fork (leaf 0xea1942a835) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1b235c6a8d3)) (leaf 0x1622bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1da1b43284d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x15a29416825)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de3ac718ab)) (.fork (leaf 0x10f18d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xce595242)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x19e3346584b)) (.fork (leaf 0xf21a432829) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x6604c)) (.fork (leaf 0x14227c4d897) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x20220430841) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xbf57723a)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61dc39833) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762bc568ab) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23bc758af)) (.fork (leaf 0x13625449883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xdc5b1360)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ae324638c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c237c6789f)) (.fork (leaf 0xfa1ec3985b) (leaf 0x139842))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xb6565234)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a233464851)) (.fork (leaf 0x1021c43786d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbe16c2784b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e23b4758ad)) (.fork (leaf 0x10d18f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xd5da4246)) (leaf 0x10e1b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1a233c6388f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x12222408809)) (.fork (leaf 0x14227c4c821) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19623c45883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xc6d8623e)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf21d439865) (leaf 0x1358ba))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1622bc568ab)) (.fork (leaf 0x1d62ec558a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16e2644b893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe2dbe24e)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 10 6 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x118a2f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c23646b8d5)) (.fork (leaf 0xea1cc32855) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1da2f45682d) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x19e32c6388f)) (.fork (leaf 0xda1ac3282d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822844e821) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19a2744688b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x120890)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a232462889)) (.fork (leaf 0x1d21a433865) (leaf 0xf15db256))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023fc60881)) (.fork (leaf 0x1ba2f45089d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x116a2b)) (.fork (leaf 0x1021f43d875) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb956b236)) (leaf 0x10e1b1)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ae35469893)) (.fork (leaf 0xf61dc3a873) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xee1cc2b853)) (.fork (leaf 0x1622a453889) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16224447889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xd85a9248)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(conC h 11 (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 2 5 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 11 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ca334648c5)) (.fork (leaf 0xde19c31847) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762744d88b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23746a89d)) (.fork (leaf 0xfe1dc39867) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xb155b2b4)) (leaf 0x1de2fc5782f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233c66891)) (.fork (leaf 0xe21bc2782f) (leaf 0x131832))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xea1cc1a833)) (.fork (leaf 0x16a29451825) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d632c5586b)) (.fork (leaf 0x19e27c4788b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x10215d) (leaf 0xd159b244)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da3346288d)) (.fork (leaf 0xda1ac2582b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2102202402803004)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x18628c41803) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11e88c)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61ec39833) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1ba3544e895)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1de33c5786f)) (.fork (leaf 0x13a2644a893) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd619431843) (leaf 0xdedb624c)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 82 [81, 90, 18] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c634c61883)) (.fork (leaf 0xd219c31827) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1722844c889) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1d432835) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1da3ac668cb)) (leaf 0x17e2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1de37c6784f)) (.fork (leaf 0xfa1b43282d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xda17426845) (leaf 0x7a0d416825)) (.fork (leaf 0x1c62cc51883) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xcd593242)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d21a433829) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd212422809) (leaf 0x5b036)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e63ac718a3)) (.fork (leaf 0x2022043c861) (leaf 0x126e46274))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x11d80a)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea35469855)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023e440879)) (.fork (leaf 0x1d22e454889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x340580a012223846010) (leaf 0x142854))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xdbdb035e)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x10e1c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023e47b8d9)) (.fork (leaf 0x17a2744d895) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021e434859) (leaf 0x11f637270))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xb5563234)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1a233c48851)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xa213c2684b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1e23b4758e5)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xd4da2246)) (leaf 0x3703e0600b91682a04c038))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1a233c6588f)) (.fork (leaf 0x1d61ec35863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x14620c11803)) (.fork (leaf 0x1c22844f89d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13623445883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x11f88e)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1be35c69857)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1da394568a5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e634c59873)) (.fork (leaf 0x1aa2d44e895) (leaf 0x145683504))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x12789e)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 10 4 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a631461883)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13225c4a889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ea1d439835) (leaf 0x13683c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1da394668c5)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x19e32c4784f)) (.fork (leaf 0xe21b43284d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x13e25c0f817)) (.fork (leaf 0x16629451883) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x19a2b44888d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xcb58f240)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1d234464889)) (.fork (leaf 0xf21a433849) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb212423809) (leaf 0x87)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1d6394718a3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x125643274))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xbc5712e0)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc214427849) (leaf 0xea1cc32863)) (.fork (leaf 0x1722a452889) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1a224446889) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x12581a)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1aa33462845)) (.fork (leaf 0xee19c23827) (leaf 0x12a824))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1422744d895) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba3546685d)) (.fork (leaf 0xfe1dc33857) (leaf 0x1388c0))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xb355f2bc)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c234467891)) (.fork (leaf 0xfe1bc3384f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xda19426845)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15e27c4780f) (leaf 0x140850))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xd2d9e33a)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61ec3786b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da39452865)) (.fork (leaf 0x15226444809) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xc3d802fe)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x144681286))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe05b924c)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 0 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ca334628c3)) (.fork (leaf 0xee1a433847) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13e2744d88b) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c23646a859)) (.fork (leaf 0x1ea1d432835) (leaf 0x13783e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e2bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1da1b42682d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xde19c17827)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1de3ac5586b)) (.fork (leaf 0x15e27c4888f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xcf597242)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d63346588b)) (.fork (leaf 0x102169) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x6a054)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d2394718a5)) (.fork (leaf 0x14622c41803) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xc05792f0)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61cc31833) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1a625449883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xdcdb2362)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe21a433865) (leaf 0x12b826))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x110a1f)) (.fork (leaf 0x17a2844e895) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11b806)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1e234466851)) (.fork (leaf 0x1021c437851) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1a233c2884f)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1da3ac728cd)) (.fork (leaf 0x11318f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xd65a5348)) (leaf 0x17e2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1be3446784f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x15222414809)) (.fork (leaf 0x1c22844e899) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1962ac45883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xc758730c)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf21d439835) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1d62ec5582b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e27c4c897) (leaf 0x146685508))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xe35bf24e)) (leaf 0x17e2dc5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3541c68621126a193a206c85508172074435440994a616444e3870a84cf099c1308258880f0d441a6825c880b05f452a4403914e228412f43ff92120ffa200c2ff06020962125c24b11c60ffe486825e87db14b43c543eb95521dc21f4c8c3118e096a1f3c4ed07cb0bf417d825887c7227452e424b94be237c12588e287c30bb4174825885e30bc4177825887bf0b14165825c87bb3bdc783432d865a351a1edc32d1a890f661968d4287af0cb46a043d5865a34fa159c2b318b10f4e1598c5687a30acc62a43cf8566314a1e6c2b318a10b3e1678c4a878f0b3c62443c3859e311a1dfc2cf18890ee61678c4285af0b5c61643b585ae30aa1d6c2d718510e9e16b8c2687430b5c6124395864a2f2a1c2c32517910e0e1928bc687030c945e2437f860e2ea2188c31117310dee1888b96862b0c545c54327862a2e22169cb7b064e0b4c5b64379864e2da21b9ca4f0d7d0dbe52785b886db292c2cb436b8742298219dc83314c50ce650b85f70ee10cde4668a61076e0e2219ac2f704b10cce52e84a90663091c15b432d9a76000469e432b82f22952019c0d10066035a194c95512ae096a18bca5b054a0174156430f94a61c4456e870e861b2e845d1808f8bf2023c52f42d798420a1c61142cf987e310408ec11d0d7a295a08ec11d14a90ad66178a9b18610ace6268291189d05163148a58817b02f45fb400b8016301c5fb82af00160c8c1928c07028a2eec5e58bdd001630245f28bee855f2f3c5498bd0828b2fdc5d88a8f1765002e1948145064a2f341918bbf062e2ebc1888b9f056a0acc16782d7061a0abc0058f051e062cba005c00b16790abe1578b4a861b0c345aa42d785ae2d8a167c2cf16e50ace1598b82856b0c3c5c84145864a0c8c1838311062a2f845f18bcf17a22f2c5dd8bbd17622eac5cc8b8b06560b4c15a8b6b16da2d9c5ad814516b10cae5bd8b7501810ca65f28bf2864f0c9c5ab827116b10c9e15a8b5a864b2f041478bc286470c1c18b8bac860f0c8c192830705a60ad45be8b7f16ee2dac5b68b6716b604b45ac4325862a2e32191c31117350c5e18b8315061e2e3a18bc31117390c565c28003170d0c465c9828317290c3e159830717010ace16782b316e10b3e16b82cf16c10b5e18682d716a50c36186830f1e063c04596430f80162cea186c2af16910c1e15982d316dd0ace16782b316bd0b3e16b82cf16a10b5e16b83071e023bfc595430780162ce216bc2af168d0b4e15982b516b90ace16782b3169d0b3e16782d31dfe3bf459442d380162cda167c2af16890ad61598b4d056a0b3c77d8ef916490b3e0058b32856b0abc5a042b385660ad477e8efb164d0ad60058b3485672d0c157ca4d167d002e5248b308013002456d800a8547002456c800a8543002456b800a852b002456a800a85270024565800a800f0024555800a800b001454080068523001453f8006851f001453e80068007001453d80068003000453c8002850f000453b80028507000453a800284e30004539800284bf293c5258a6c84bb29345248a6a84b7292c5278a6884b329245268a6684af002c523800884ab28dc005425390a2001a128c84f000d093e4268006849b212c003424b9092001a118c847000d08be40b80028457205400142299026000a113c811000508864078002843f202400542158dae001a109c6d5000d08463698006841f1b44003420d8d9e001a105c6cd000d081e3648006840b1b1c00342038d8a001a0eec69500050756348800283971a3c00141c98d16000a0dcc61b000d069e30c80068347185c003419f8c2a001a0cec613000d06162f1800282ef177c00141758bba000a0b6c5d9000505ae2e9800682d3173c00341658b9a001a0b1c5cb000d05862e2800682a3170c003414b8afa000a0a4c57b0005051e2bc8002828b15dc001412d8aea000a095c0070ae60012094c0070ae20012093c0070ade0012092c0070ada0012091c0070ad60012090c0070ad2001208fc0030ace000208ac0030aca0002089c0030ac60002087c0030ac20002086c0030abe0002085c0030aba0002083c0090ab6002a082c0090ab2002a07ec0090aae002a07dc0090aaa002a07cc551001103de2a6800881eb152c00440f38a920022078c4c1001103be25f800881cf12ec00440e587ae002206ec3d50011033e1e9800881970f4400440c584ba001205cc25b000902de12c80048163095c00240af84aa0012056c253000902ae12880048153093c00240a7849a0012052c24b0009028e10a800081430844000409f841e000204ec20b0001026e1028008813304b4002408982560012041c12700090206091800480ff047c002407d81fa000203dc0f9000101e6058800480ef02bc002407581560012038c0a5000901be050800480db020c000406b81020002034c07d0001019e03d800080cb01e4000406380e20012030c06f0009017e036800480bb01ac002404f80d2001201ac067000900ce03080048063017c002402f806a0002016c033000100ae0168000805300ac000402780520002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x295228ec3fd07f6096228ac483091229ba284c8bb1182097a280ca5f11c62c44472442d91be297a206c97714c50846490892504bd072e4df885d135505d63958a5480b7091c52e403d88762a7c21a403b80b616cc52e40398d0e1a2453840358bda193a015ca5514ba142c25684bd056e05e4053802980fe0972013ca590dc21d9c3e2402580520094027803914a6009c2428a5314b21f6431086e70f8e14042a24027842200f401c803b00ba00ac012827102ea009c532840d14b6294c36f89c714b21f643fc84150f8e1f2c0e5862504b6298442e89ad13c210b2013c035004a009c06a8a8d01b505d601a8025004e05d406c83b714c110b652e83bd085110362a18a608423084401c8a5314b21f642068a568423009c0128035042200e452980d902ea295c28a842c894f12a42a4449794b21fc43af87c888b71f643e24459923a245c12f444790ba25544d5440d8c421fc43af87c885771e945384211876e298201ec027005614dc01e8a6508be0bd4530420d90ba21aa101c40310d905b615d8a5c807b05b401285370056017401e84288347325c656403d807a009c0128035034614dc06c802b0076296c223803914a6147422c800304e2271c253838d14bd05b601c8a530076296c4e3853700ba00ac0128429009e00e40148035004e009401e81a304e200ac01d85370a1203645298211040605b410687d914b1084601e803b004e00ac52d8537088e00e401a802503460364529849714b1083652d8447041a1034108825a841b0e3452f420394a6152c101820d08b614042a2454b8fb229622a4c247058514260138025006a068c29b80d9005600ec01c8a5300ba00f400185090fb22962284c42914b6111c22c84bb14c20e342848a5f104a097a2a3c8e714bd088652d8221045221aa24cca290931151652a8183153e101229cc45d10d908361068a528a6f0edc53045358dc214b635186988a3f3abc14a8eb08a3b1f6452c451b8d46096a197ce0106a6380a0d1c02b151a017401281a3057e009c197845e8347068c01c8027007a05d45468a530076296c001802b04e2271c52d8447094e0e3452f45158ffa1ffc06a450785ca13c225cca29145e1172253c4bb14a6296c2f985ed081a2094253825f04b61ccc36c870e894f12ec52d85f30bda1034412825b0d36097a1c6ca61071a2b0c1c441a383462962248cdd31bd1123e72082931c8512064f089b4881f3b4428341d5905a298a0d1c027004a00ac01e80350076296c01c8a53151a103c0ba805d000609c45308389012e075452d8a5314c20e241c68ac314be111c3ec864f0c4a1fe44e381a283ab0cbc15f41a394ae110c0d1840d04b61aec0e5878e82eb2a3401c803b00ba013c01e8029005600941388515090229645298a5b138e29543ec86e7082a124437387d914b6271c24788571356075452b87f50f961f1c0ba863904b6089c25d449194ba0aec25c89ad136221740ea825b0c4a05d43e244818a3600e401d8515094e2994546805d009e00f4014802b004a009c1388a5514b629842488ac914ba0e4415d84b9126a120228dc4a714ca2a34015802714c20bd41c44515894e299428a854314c114560158a8d094e2994013851489d713ac52d451794c20bd41c4451594c20bd41c4451187de13b2262c78f14ad129e546805d005600942148271004e0094014804f006a00ec01c8a8d0a22294c52d84c5094e013c01c8029006a009c0128a8d0a221454280846f080914565298a590fb218843e4875f14ad131624789c710ae131452c44a780562a34012805d0a2a00e4529803b14b6271c0138025005600f401a8a8d0a22111c530885710da129c284840309ba296228ac2bf004e00ac546832f08bd14262f9850914bd144652a8a5301aa080452b8a590ebe1f6421e450b94ba12b415d450985c20e22257c4af1db5141e2578ed88a031fec52c44fb89ee2a9c27644dd94a61f6426e44eb9116220443644dd8dce082a269c83114c5082e529870d04161c2a108ca530dc61a6c385420d8422083438444c98dce26c2262c7d90c421fec37389ab0f9e1da419442038406294a261c3b314b9130630e85e487170e2c53044bf8a1a13ca25eca55095a101225dca5b10d62c5443444af9daa0a8476b44a794b2009c015803d0076296c01c8a530882125a250cac90721080e10182050e11126e3b4876704b511ae468846a893328bc53844978fb2188432744858dbe29643ec87f70c421f1a240ca53138e121442e8a590902125637389b08923296c42b8a53138e2954247820114b21f6420a86e714c21f1c4d5862506520754532825b1592089c1c8893510d5123e52a8405153e060a220c44114c1121e0c2825a890b26b43738a588903294c3ec84150c9e0754312825a885b29643ec86db085911f62a18a60881f29643ec840e88d7233c12d418383062952233c7a104bd116e52b878f16161e1a0d1ca5b0c9a110c0d1820d0806116a22fc38914c1117645188a514e1116e12f882510d110362068a5a88b3193c578864c888f24d4222c38d14c1110e529870b15f61c22220c92d126a297c1708390887f20b45088976887b296437387ca8497092c52f442d8ebe1f2a214ca5d057e2acc15d42bf857e2972212c2a10a71107e1de8a5c883b1ac4531441594a61f643738408882313c4532440f94c2) (ReplayFast.packedGroup 6 0xf3c2cc8d60879f16bc6b743c38b5a35f21dfc3bf078616646af43c38b5e35b21dfc5ad1af50cb619683bf0b8e34aa1dfc5b11a710e9e1ed83a70b8e34a21d3c5b11a6d0e061ec83810b8e349a1c0c5b11a690dee1eb837b0b8e34921bdc5b11a650de61bc83d1055e30dc1e143798b3e318a193c327079e0efc1d38c34864f167c630430d87021614186837b064e0de42d942ad92a61a943ab8630842f000452d82ad062e152410b441f90c2215c20f845e87cf299429583e68ad3380470185690b851a2653082f9076e0e22151c2a3148116fe29585be8af315d44d884b514b915c652987350af114b6141857080b727944f0805b087513d6143852c8013002452240358c4a00d21a2c28309810d061a18ab50689056e1a38a8d068105665298159152e056a278ca6509ea2b2427846878e622952276c4ed14c913de27b8a648cfb1e3452b467b8f12295a33ac78b14ad19b63c38a5686330c6452f466b8002206214ac29513d919a64bc8a628ccf0a8451d454f8546153a1c9c39314c10e461c88a60871f0e3c53046658f922962331c7c514b1197e4728a5e8cb7238452f4373823a0dca323c001042d191614989488c8321cc52d463f90e2296a31dc89f14b918e644d8a5c81ff0a1c07f431b8636297a18ec31d14bd0c861908a5e863f0c7c52f40858506021201bc271006d05fe0bf8a54825f0a44097417b82f629520afc15f14a518de0ac8a5280e7000c039415582aa294a319c15b14a505760ae8a528c630a1c34c4209800e082215cc2b914b918be1568a5a85570aac52d462992f6298a311c71114a518764348a5a8c371c2c529461992fa298a30bc86b14b518561518a408c2721bc52d42c18582297215bc2b714b918464ff8a648c1f0024522460d93f22992300c7cb14b117ee4ba8a628bf3280453245e593fa29922edc9fb14c913be2778a648aa70a0c2f2444f8f9a2962224c7c714b10eb63e18a58870700242a943158892113c53742af875a0abc60a8be51816303460b867917ee2fec5f48315179e05145e842af8bb60e0c5fb8be517d20abc18a44599c02116470145f594b21f1458087c8804f29643ec802682af055c52945f1816a02cc12c45e98fae17dc32945e399221cdc649443f887e298a2f0c06104b9177e4d88b17135116ce2d98b7887070e0c5ff450f8a1e3b2a2eec50f1d91176e1c18c00861b0c345d245858b0a2ed227dc26b04de098c27d89a88bb321b452d45d7936e26f424c45d59d4a12d475345d3905a239a176cdaf059a36c20bcc28305da05e22e8cce30f3233922e7ce01121e380a2e6cce30f3e3392153c59510e10a96019825c815b296c15280ad054d172e39d81a904be1726002825c8b8f34841008d1e8b8b36bc4548db08b87247c53845c18f0a295a154c2a914b516fe123843a8b7727042ba45b994be0b841cd83208aef100c2bb825e8303060452a45b784021fbc52a84b300ae0caa2dac11b14ae1fbc52a4389871e2ae41c4455f94ba098c1de855e8b03278402c89a889f7278452e441d895a04d423f438590be1624435437f8dc61bac12d420194b208043fc8a5486cf13ec532434f94b6058c0b58868864b0d9c4878a5e857b0af452e43238df61bf412d43078966157216bc2710b010b3e37b86ef04b50446088841d14a50ad652d8857137e21ca159c07d0146096206dc0d5151a036a05ec34f069629ba05dcdaf05b236c2005c2b50b6a0acc1678311187a0b5c1c2837f00160c1c1918325183a302c60f8bcf17ca02ec5e88c0d0c5e2e8a05dcba9177a02f45e78c0b176202ea05ecbcb17722f245ef8bef017a300a1bfc37f17b22f945f6438597ca0e145f78c050016307a2dac59f18cd0ad663d8c790b6a31a415a8c6a8b6b0c4461c83c707a60ed62cf8c6486230ed42da8383180a0c441c28bf08b6b306c1c18bff17ee30646068a9518150e0e1888be517d90c561698bd486230b4c1bf8bda85a70e0c2da85b706220c542d982d28b6f0c345d345b58b0a2eda2d9cb7500762dda2d8cd2d000e34ba2d7cd67000a35a22d6cd750b5a35d46bb826f14c116b652d85ad1aea298413d8d768b5b297442d8d76879738dc1e58e348b5316a45318e9d13a63a6a2d4ca5b0b52298c74d89d51d3916a65298e9b093e3a72287ca631d8e143c76245a39dce0a8c77443959dde0024778438586fe2f7c1ca858506462eea1bfc3850b460c341bf45a38b0a2ee22cfcc5b14b21bfc62e45999ab609246ac45978232061c0c0458f94aa062c024840483eb338c0fa8ce48b0b2ec404b8bb28aff302c60686850d02097a0becda91b7a36fc6d78db11b462afc6cc41798116021203fca5502f201fc0be457d84be0a3c12e457b94ca284c3a889fe8af3162c3894577904a21ca2bac9b1163226aa2b9c5f10ee115c646585ed0bc915be42b89bf135d113673d844d1cf915b646e8a5e8ad70b7c16d825c8ad33804701832f1246297a2b3ca6513f22c744ff433585e60cd22b2c07900ea077a2b1c9ab160626ca2b0c50f14c513ce2798a648abf29741ef825d009610a2054c33d01520d0a2aec2470861156e4a6894f04b515663868a528aaf29741e28053056d15563748a588aa30c0c530450f942a143c532454d8ce6097a2a5c7dd03f6294a2a4c0a704b914de5298109030e057202cc86310ca096a01dc03b00b2))) (q (q (ReplayFast.packedGroup 6 0x298a1d1c84f126a0e8c52d484f9262297a426c03f006d1fd652d84030fea097a425c431087208fc044825c9093296c201825f104e1902423c2d104b900265168008908b0a1c12d48439922066c649484199c61e8c672483f8bc631fc2e5483d9bc220e66fa8e0a85a72f94169406580ca0c6241bcdb9106b36346d1473d99221cf464948338fc60ce2418ce7b131a39f2417cc91031e324a414ce0106c6380a412ce5f1cdd20863d3825e90370ed41e9481999221cec64948178a6214ac2f248159972330214ac29514e1204e67187a719c9084670082111c05081e33a82070b8100264ee80089023271c4d5419f8a8e067c216480f94c6252c41689bf041d20361228430901720743354809896e295231cc27904e609621f1ca5d0c722c4c1f148078b4218e2402cd4909a6352a401c0970679200652d882d05691ffe318825a8ffb091401e47fb8ab615ba3fccdf91c1d1fde6a4822d1a9518ee52e840304be20f431d47f5904e184a0b2c61b02ca188a3f6c37f13551f867318e731d090c96192825c8fbb3a9425b8ea68fb71a742a484af0d4e0ed420783d28f9b1e5412f47cb94c20e3c55d838a8f93330466b47c78bb22c3430945ef8bde154a3e2ca5b0806097c41382b48f3f296c2c685d90f3e05ac57286548f7b17ac2a9420f881a083c30c47bb94ae1ae43c9867c8f6f296c4df87b3905a05a630b81690c811ebe28684ee8f5b297c4168a2708591eae52d859113a2185a3d0c92d0b2217dc3f1864e8f3f05ac0b48650867722d44588a70845b0cec1168a5e8f3727644db89b28c1f277430747998492240419e479793b226e44d9471788061e8438b4791835a06ac38e45ff8bfe19c4337478f8b0e0b5a3c6c6f10dda096a09cc13904b11b9637286e104b50fe64ac83f914c91e2e4a5852b06cd1e260818787823603fa3c2c103026203fa3c1c6f313c226a23beca63144e20b4334424d8c520934206476f903e19aa3b6c7d50aef1b9c3e741978aee296a0c8c191032e101a3b1c13514a6155422d475994a6062c02081588eaf08743234749848a191a3a3c7f114ad1d0e0c3818b080d1cfe09b83ac8e630fdc1fa82588e5f055455081568e5b061c0c5825c8e571b9c4e385748e4707ec24b45bb8dce16ea38fca651422252c2ed471d84fa09fc12c471b92a2254c12d471788ba1e6c201471392a21c4641f866a8e1f383c708832f1bea375c6f0470794b21b6c3ea86008e031c1c38086008e1b3974738470b9cba39b21ebce511c5a0f5a384ce071c311c166ee8df68d3737746f846999b6a372a1bdc37b1b3d1a5e6c48d9e8b6336246d245ad8b6216b234acce919fd1a4e6748d048b3f167c6694691997a334a347ccbd19b115f62be8cac87430e84644468d98de3222345c3a11905172e6378c828b8f170c34d8e1a8b8716bc34c8e088b5f166434b8df28b33166434a8dde8b330f543498dcc87ab0efc2e38db6877f0dec2d78da086f716641bd83bf07aa35422ccc5991b150dee2de837b0d22345a2dec5b30d1e34022d9c5a90d1a33aa2d4c59f0d1633522cfc59f0b8632fa2cfc57d0b6632ba2bec3cd0b3e32621e6c3a1079a32121d0c3b9074231c216dc2df115a22dc16d857c8b471ce40d085ca898323442f582830eb2181c2604535850e254c3b385348a67201c3de451f947e16f2193ca3d0e8d08d6299823485a70b4c5fd83270b52304a1dcc2d30772168c5fe450f8a3e143a354c51f0d511a7634e86a88e0739e474546ff9cee3a2a375ce791d111ba673b8e888dc7395c73446df9cae399a36ece2507b51b666ff8e148daf37f470a46d59bfe384a369cdfd1c251b466e98dea8d9f36ac6e046cd9b5a3702365cdab1b851b266d68dc28d8f0f446ca432d9a160cb2362cd0d06591b0e66f8cf48d7f338467b46bd996a332235accb71995002e0058ca48d67002c65142d38d660b4c5eb46b397a62faa1cacedf07290f4e76e8394878f3b7c77143b59dba3b8a157c2af19190de61578c8a80170abc0058c8e86230de463942af8d660ed41e983c7055e0c4461d46b386f231da358c37918e90e567708394895f3b4c257450f9d86143a354cec10a1d177675f85dc8d4f3af42ee451f9d32147a34ece970a3d161674a85848a933a4c2c2448f9d1e15221edce3307b50f6671883d8879738bc24783cb1c75123e2478e468d37381434ccdef0d2f376c34acdc90d2736cc2e3cd9d0b5f16646c343d19aae0f421e7cd55079d0f0e6a983c28b5b353c1df459987aa16b42d78d4d0b3235722d7c5af1ad516b62d68d78865b347419643a79a360e9a1c0cd19070116c668a837a87ab1a441ea85b11a26171c69145b18b6234c2348ccfd0d1f339c346ccd10d1732ec2e1ccab0b6732542cfcc81079b0e8463643b998220c9a1d0c5a90b3e0f341dc8c33181e0e822cfc59f18bd16a65fc85a397a62f9a186cb6706190f765b2830c872b0f741ca85a31dd90e561ca8ef487bb0f742d485a31dd516a61ca8ef28a3f147c75685a91d45147e28f8eb68b0b161475585a91d41161628f8eb48a93152475485a91d3d152628f8eb287b70f6c1e58e3e87b7123c72543d987b20f2c71e43d9891e39221ebc3d7079638e21ebc48f1c890f461e883d70b3235921ebc5af1ae50f462d68d80879f0f3c1e885991ac50f462d78d70879f16b46bf43c38786) (ReplayFast.packedGroup 6 0xecc5304999925a26624cac2f514c110f621e8a58916729841d9826307210c2609e88b2813f027c04e8309068d088e10e8a5b0446213c32047998a621e62389c8cf0e251e260988788854f0a9c52d427584ea26522d2c85f0b4909861fa8260927b22b42b588b70fb524c673d8e7d089a24c2004c93d00111f1e3e38a5a8dc31d4c35086e10c6108ce1168a4904651a36358868c93730b84436466d8cda295a4d3c82d137e185a2f2ca170bc9269651885e493470fc41f9825893431d542ed49998bee26624cfc58d0c7d267628e8646933320b451388e8932f20b452d499587e221424c9ce2107b1263602a8036930f1cc44284751929628442fc44d3918a134a37bc6a50c6116962d286f689a70ca450b875109a526162c182d6930720b43d540d981ae2a1406c46dd8dba1b7a2becd851b190f361e6857d034620bc63e496f9cb2378c6fd8e0f1c4225ba4c0ce0b12ff230470e83ca92df0f6445f8e63112a23041e5896f1c3925f64c18e7c92f701d403c81e092f3194c56e865492ef1d743ad825a8427084c12f4975981a302c07148959cb2397c73a87030d3a12bc43e840f0d4e22542a4454b94b2152c4b9c4491612198a4b7ce0b0e0a0b946eb496d8ab6208c33542dd9b6236bc16a82dd12d729742e28a5a851b36bc2e2828d14b525966d78abf1b611c2638483d692c7296436d87ef0c01258652c87e90fa619924acc85710a626ca0aeca5302be2a0c0ae49518736297a4a4ca59075a2bcc300485b8cea2be433d427b8e9e18243de426f84f609bc52e885b14b5251e05b825c928b295c66685d119ae33b2449ca530b22224a4a1c6c71a0e1b3c1d38491079e1b4c6c886dd1b4e1b7c6de86e91ba21a746f284af1bf221f4707840f1c421a9c1ec87e18a9222fc3f048879d0a15220bec17d110d165e2cb8a54928301dc1a045b78a1a13e2055c431015610e2177c5b50b6d0986177821d04c2214249dccf3199a335a49cc3f10e9124d6420881304bd24c62298a6e8f63338c3d88ce492570254042491d9c1e3a147108e7307b2246645f8e62922f091c0ad4913895a0caa488caad0639242e2f9825e920f12ac21845fb822217ea482c75f09a728c4501422d845a134c52d490394b21b9422d4901852629c2478c10f021623c452c48ff8fe21702285c0570a1523b64768a62897b297452a804d095a05b403184bc91fb1f640818a5291eb1f5c2fb864e91e721c4001825c91e31f54372866291db19a457b861891cf000c1ae825c91cb046c21848e394aa01240fe818291c329540bf8a850301237e4e389b481e31fbc52b40dd81ba03c4537470794b21fbc38348dd811a0c7246cc0d500de0342243c14b0452121a46bcd9914ba36e46dd88d58b8a361434b424f8c8205a4127825e8ce324b41d18a5f05c20e4a0d0cc91192606840d4825c8a9b19c42a6475785c609143ab487f818a09723eeca550232061c0bf47db8522097a32dc929126629c22a3ca5f0a8e196a188c5d518fe29545298c6b105e0c446438c9a87bb0f743ed46dd90fe1b721ebc7dd10fe0f5a247c3dd091d0f2e43f83ca8d63175435845ad8fee16b21e1c7f7078516ce2ea830d0b6634121e7c7f7079d1b1e3fb86c686f317541bc48d38baa0c421d0c30d0baa0e82157c5d5055d166618687f70baa16646f843bf8baa1fdc18683be86f70c342ea87f706f5167e2ea830d0b3d16a62ea830d0b5116be18687f70baa16ba1eac30d0baa1fdc1ea8dca8d170c342ea868a8b7b175418685bc919b0c342ea85b319fd15f62ea830d0af90f362ea830d07990ee62ea830d07710b4e2ea830d05a51af600586bc8d6b002c35a469d87ba1a72287c3dd0a1d1aa61ee86a88b0b0f742c2454987ba1522371c7dd0dc51b7e3ee86de87b321fc1ec43db90fe389c1ed48c18fba394a45fc7dd1ca922f6312862704b522ee4998614917318943138328915f096419a87b5848a0cf2027c157009e057239aca5f04b622d440e842c8def187c37b878e8b1726dc4de8a708ae3294c2b8858b0e6a22ba3d8c7b50f62097a45ac8c91196096a459c4ab02360caa457caf70ab10b6e6d782db1b6122ae4d286629143338c0f98ce4887b1d7c21e435786ae0d7c537489f84d209b412c489d94ca1d7c518860c91371d7c52b43898712298233ccc0d0cf2302a3e1ca5f1bb20cbc41e449794b21d7c52c84970fe22bf43e148959d0e39ac73748938fc6186a448ce7b10e239f2445c30d0baa0f340d1857d0bc631fa444c2c7059229ba443cd9b14ba36f46df888585da368c6c18d8c90c312bc353840f10f919b63368b050b811fb642a885904b51ace4e387ec870b26fc4d9400b8baa1acc4308c7d100a0e14005486186f2002a402c82f18d11f7672683f91c9d1756617811118610f762ea8a5d1d4e1f74430430d900a0c342c983dc900b294c402830d0b2a0f72402ca5b07ba010c18647f78fee201452d487f9c560e8c714487d9dca0e521c2c311055d08c652d8589070a08c42ec487b880614242144873895210c2438c98d1316097a25bc4b7095626ca437c23f069a056a436c24707660d1a435ca31146a13da434ca310a620d1a433cae50ca1151e5738546808f009402380368c0b12ac23f43458c0a0d12430c9e114a9214e4e98a628887294c4e886af08850a8e4e182a290a3090c323484f937e)) (q (ReplayFast.packedGroup 6 0x24b439a4045804a0112547c37b0d312a1670083591c0511862308a5894e7169c3c74a1b915a097a4b7c32f1bad206e257840f10351a9e353840e88e72acc53041578bee1e84566815688db106c038446188da11844b7847108e611bc3028a5514ae1fbc50440678c8e019c12c496f958e1d7c52b487d951e21f2036ca1b151e01b21e6ca8514e60f3244aca8f12dd0c3650d8a8514e60c321e8ca1b14e62a141e8488b951e2252404ca8514e6222a1eeca8f07b91a6650d86988b6729cc54285b28da3286c3684491943612421d0ca730741166650d8a73150a20242cc437b94e62a141bd459f94e62a142cf45a994e62a142d445af94362a1453988090b5d0f565398a1b150a0f52345ca730d1516f65398a850b7923365398a8511990b4e53982d283472a140d146bd950a1af2005ca85001632d466544af951e12ba207ca8f081d2b6650d8dce95af2a146594ad5950a32c2567ca1b1ba12306460815689031bcc4df894b10ae1202566c92d0b2a193a565c05912d91eb649687ac958f11b42378a6514c20bd42958366958b22f413d4045808a00da548c3bd08bd0e2e1c58a9107251f363c987cc958705143324ac1807e294255fc03f14a12ae62f8845e95670edc28b43bf950a286c53983bf0d322a4c1ea4861951e1aa443047478e8e0eb2558c8b7051e21c24f1ca8f1cb21c1470889931232278c44a4007800e29ba2fdc1110cd22c842fd4aaf99de32e43484509851e1422018c03105852ab64e086e713552aae24f86368dbf1a9436f41eb83d629ba554c5250a5e27e2349c69307012a965328a1313412a764df894b13552a6e062809904b92a664a58384822f045c08080fe952b14ac44d8a64952736644b28d9a951f3b342988ece8d6b2a1465986b4951b337449d4a8b8806142452e84a904ee091c1d982c08a17142c52e4193840219920c8c191032602f21a7c65315be195a0f9ca61028a0ef41c6416b94b60d3c0b58b170c7d07be0f981ef04b92a1e530826f028a117c1db46f98df204dc52a4a85994e32a43b0ca590ec2295a1dcca7317ca0ee209dc9191ce504e609d813895031a5c53fc6950b59010e2c9804314a529f634d870894f729841c88abd071d29e62a8845e92a3275c4628951072129de1d1839294eb0ee4539cbcf028a2f42536c4bd1b4d29ae52f892d0bee15b2534c85d10be096a33cca63137e1862185c30b068d07a61ef81e911110ee61dc82d30cf22fda472c731048e23924e6c6fb0c6125e632a865312f2010c0fd815692430e644e6436381260d8a3edc35d12421f6a1a8c35101260d022b5cdaf0ad636c2429c38119da340a3fbcdaf127a36c21b1c3630681175617283ca867f0cf4560833e8b871f0c4bf43cb880e21bc1a1809304b90c3640483cb0baa1fdc18685c31c3d0e06404838087a320241e845ad901216b21d3c809074d1b1640486c4865b202419643bf90120efa1bdc80906f50f5640483d4863f297c12e8407044a0c7a3edc7db04b9127e429849f14b50b8e1718a67846e191a528c0b500a200da281c4fd0a0627e2040c2470b7e02042184a4f81fe0f9420849438d760ab2036c809198e1afc66d832d102a250a033c06700da0cf2483c11d0d76241c52a4071868e01c419e4a4d8a5614c43084a4b8fda1f1a0becda902f9292631087d70f9d291e4a786f690fb37846fd86d90dba1ba434e84af10fa103c35385491d0a39cc48c89931c1e1c3c2e78dec902b33c449d85d1102923ce4a785ba916f115422b825c8e8332443a08c928c4736bc45b8db08427115c479416582ca084c31145058a0a153a246c48d10a6296a522cdaf1b6202ec423424b8496297a521c00504bd23ce22a88f290e721cc25489d5810210ea125c90b0495242652f890913a929064a984f4947f29741608a87057928f66d785091b6128ee52e84b300ae0ada51cca350c6128de25a8461136128d608e86bb14aa12cc2184a2d89662972512c9d70c19127e24f8a631382294a341c6830b1a1932404cd1103f6343a157c809055e287c64342af855e327a50fcc91192631fc5528c7c9437371c4eb8dc49433189c3c747ff8e361ffa50ac7ef14b128362b08a110639282652c8a078de625224ffc94b14c527f60578318847308e4323462d94c619a458786288c5718ac316825a93f7297402b83bd056d27e60c6818914dd27c64a5849b140527be2f6855280670edc01949ed98d61a345298c9b193a20bc63e85ca93d70dac52d49e994c20ef431c838c93cf295416781748aef1fc4310857693cb18843e749e392fe1cce7058e0d0b9e37b434d46ab94a61ccc355862291830b5c3c788c093af0be453049d59056151a4e9ca0514e127361cf8a6e8333296c40f87aa8327064c0cc84069393338c0f78ce4938b297c18f8a8b064123060218a5a917f28442fc46e38fe20eb235fc6bf199a336a36fca63142610320cec651033a193a2fcca650bb62c2c2fc42a5828a198a054c335076e02a415243db87b61b8a1e1c3db0dbd0e061c083c286f30de464f4809855e3282371c8bf0dc5171e45f8e6487af0f2c7038e1e87a30f5c3fb830d0baa171a1e7c3cf0fee0f446cb47e7879e364a25ec3cf1b210f2e1e588c087b3388c1ec44b5896a29744f3880883f707ec3f38a52805712f40154987802a261a4b6c11512d91e2e1fc878a9377) (ReplayFast.packedGroup 6 0xe445b48341011e0dac41b8500873f14ec1cf8504958f2d3c4ddc323124725dc3f88948923f1d2412c4837923e248c2c546b58a56109c17e8730886b294c137802d096629745308a5b14b2218c54f86f90df60c8c45e8a5704770a0c295875d13de2afc04b87310b3622ba016ca6314b212d452a86f316422b1c6358a53005a12d45318a5914aa1bcc590826f14c22f9453a89ed15aa31f42e582f50a56296c12382ed07662ca44368e5905ea14ac0388d8518d6234c15786b515ae331c35f8cf9065a1b1c52a8b3904de1bcc52d8ded14a63a3452b8ccd0fde336c4a48e17102a1d2c3ad875d0ebe341c65c80591d760e9c6608d9b086a12f466b86cf0076369c11d8dbd159a06845a18acf0346340c368869107021a5441b85ad15b21a5c6f386991bf21ccc36c870f12fe0f6436e89ba886b3aec70b8ccd14ae14ac0388c7d18d6294c25a8e8d02ea39ac08e8b2b086a141c0628dd703422c12563ca5d10c6219452a814314ad26ee2e3888a82871fbc4bb8948805b296425a849f14c62dbc5298a63093e12d44dd86f9164226c413783f9129e298417a8749005a12cc098813314ba2dac12c402d896a26ec52c8a6118fa29545298a5b0df20bd45ae8b63093e26c41fc8cf91cd6298c4a68b2104de3aec0a18c910a5631ac7468a57158e297458283b31bae0e6c2838391005a2c425b7ca650e3e2d8c4a587690ece1bcc4d98059145b28b452a4b6b85060162563c86512ee2b1a582ce171b0a234c6438c9b15aa295c1578ad7198e333466d88151a0e0e9c25e86b50d7e0cb43638a5b14ba366c17683b91b4e1b3c2e58dbd0922068c5678aaf1bca340c5828b30937729845298a5b14c6127c52c84b516de298417a89bb14a6296c531849f14b212d4431886504de2da45b581ab1672295456083f50e912dae25a8a5914a6296c4dd886310ca09bc53082f516d609bc4318a5314b6127c25a83f913621bcc1918a5505061cc455f4b6b8e922dac52b4b6f936626b41fc81dd129a1bcc37e8323117a295452b828305ea14ac4bb89ef012e0edc19e824516de06ac44f8ac096df1e2444f8b6a96db0edc1c84b6b893e298c5b48977158e29543c48ac096d30c8c2ad89b095830a0c5608258958f1bcc3f789488f6b14ac12c83e50f6926ee52c84b514ba12cc24f8a550de626c4531894f129a0fe4590826f14ba091c29589bb117a298417a8b0914aa2ce453186f31642294c52b87ef075a25dc138814902ea0bf408e8ac6928f018c4a34b6799362b52590c9ad164226a25b2c81912692d8e24f89ff13612d8673d844d1262106c05e83ab068d2d7e44f8748917f29944a588be96bb127c4d8878b14c5099e1338b5a966339646f68df90db21b745318de10e1e37d44c98e5910fa246473d8e7d1062222c22b88e713010bf617e8b509657296c52e82ed1b0a31ac46982af0d6a2b5c66386bf065a1b1c6cd86cf19b6205468383a7097a369c6de8acf0da214ac1238ded14a6104c73d8e5916622b6441b83811a062cac570806d1bae0b9420383468a0f143428345a38b46324a5adc3e5130e09625accdb915b12d5e2e581a296ab06ac0d68258961b06ac2718b0c84df09bc5304b538a1a375a5a8c0950679065e4968196969f1d741a24b4d876e17c41c44b4b8ebe25220f0c5f11255077e0ef8a9703c124861cc839f14a624844fc81f702b92d260d18cc2968f24841554b4583461a425a1caaf19da068c45081a08fb7380470188290fb52a062ee840e924b2a0434c47db924a1f6a5a0cdb915b23782168cdaf05a236c256dca1115b519e641686788477297411d82c5057d2cfe5668b3d800a24d259dcc91192606841478738955f330c5574b398ec2295c59bca59140f1fbc5034b35800a15fa58ac9191d762c52599c3811986340c557cccd128a335c5574b319bda379c5934b2f9422280a596cd0307012cae00f80231392068467681a31986335a043c087010921fe1a3807110fd2ca652d804105960aa2593cdf90db21c3c36e8b2593261ba448c8b159ce63a142a48860962703b45374b1183562c32155c2ab14b52c360d684df16120962585ca53031601740ac4b098482191a0abc7d702ad2c1e03883de8a0b07e42824b05870218be41b8ad8855718bc54182aa8b7b16f42d64b038166025406841978806065a580c58d0bb115be2b78a6292df39ec5588e7c92730bec49c47339bc637d4399896f1c15237e37388de8b3706ac3c2451f8a3e166a57fca63105a26fc513840c86f70dec1df869905da360a57ec6970d3126865328a171341258e52c875f12c52bee52c86e70eaa198a19dcdaf067636c246fc85711bd2be62f6837e8aef1d7c2bb4af7905a15b2578c75d15e1194e0b18652906f366c52e8a5b1b0a0bb441b46ef8dde1aec5234af380b21c42578c60913dd2bb61918adc95d71d6c3ae805912ee156c574444587461112388c823129a1c42574c8230e212b9e2c288608f5b17dc3d64ae58b2a2b8e496882d0c2d206e28785dd10352b86414825d06bb38041ae8e0295bb26fc42b89b481ff06ac07f48e79c02380c41488e704210d162f6834495b720b4216424b9212092a39cc7390e76097a566cce303de3392563c0ff04b116762ce89858646261412d40ff820603fa3e3c2f506cd1ebe53282eb0f5d065e3e3858d032d2ace147825e8e6b)))) (q (q (ReplayFast.packedGroup 6 0x79e0f481e711110e6637d8af3064506a652b8a59005a12d40d4874b140e29542598b8914b906a652c802d14c212d474680f91972298c0d48acf14aa12cc2528d990e22333472c8c6b11a631fc6438a5314aa20bc5b38cc11b0a33e41578cc519ba24ec21a84bd00161afc2578da70d92385c564853b14b6173c137886510c62b1c5fb82d312ca2abc3488b2d1b1a05f46d186d113e23aec1db85b30722375c1cc8ad717ca07ac36a8a7f0dba1a5c56c83d513c506a6529802d14b229846c28cf918d6234c157800b1972331435f84af14b6298c7468a5d1b3612cc1768a5518fa1b3c1dc86f30fde321c2e5894915aa1d7c6608cdd127610d425e8da71b7a1b441588ccd03512e263a585f70fae2bac5318a270e22218c02c832316a71a94523894915e31ddc3b84aeb8c4a2bc2388c14b0df61c4419188bd15e1278e6f08dfb13c527c65088a3113e12b3e37987ef029625244328aea8353335c72c8ebb14ba12cc52a8a5b04c60bb42518d9b1c2e33e4564853b1b0a173c07c85b30722375c1cc8ad703d61b5467686dd165a36346d18b591bc237ec4f18b5114fe1a440d18c91192620640d4896f1cd621f2158ca5b04c60ac4539c371055507ae6718ce503ea07aa44acebb1bc622546fd8b530821168e2d18c9093cf1aec4f348e59cf6084c73e473999221ce464948518a0e375a3a3c5c71115145e53083b30a2d1406487850085ff0bfc428459d8c4e042c2ce436b86d62982007c013001e2392362c1450ec21d1a11dc23b14c115de3ec85768ce319c4530461f90b2187c53943cf8d8a0f3a196c32d079d1b1e36286c6895f0cb436343c7895e0f1a1dac4af07691b4656786d0970f2b3c6f34ad7959e37921bcc37915ad0abe1578ad6874f34241d34ad5993a2b52036c00b00d9293e5278a6496fb0bd45ab4b4d969a2982315c62b14b1065e0cb8a5a8287050c52c492392462962548c14515212db65b68a608a0b141452c4adb95b6297a283c50714c92ba62828a589537230c57441d58916296c24681d5097525b6087896c930f00444c347ad96fa29621cfc49d073d1bbe3a686ee8bf71eb452f438b871629820c9c5fb14c505ae0a2819282c7058c0b542e384360b8a51bc49f146d0c261848a548e671ccc3e1407980f22a6a5a9cb5313c52e161918a69135923fe52b860b11fd261645e816113092afe1368abe97070bd45a64b6d85ea2db22f7c6090bdd2c9605980878122021a466c133026209622d6c8cd0b592afe0998abe89431b747078b24888b1fbc3a587ce86d70dac2508444970333b434945b394c20bac4e143818b660e0230ec63f162e187232fc90d0cbd1a3e0d1868e90371524247881a881f246472f8e731cde3a147408549081d20e641c83d896ff2d3c5904a8583fa0822003ca85000e15a2188c31115a927b64f68ad495b336ec56c4b4f937e1bec37e8a69169d2df631087f10a092dee100860096f304cc098825915812b2e37e8acb06452dde3f7894896eb299419489a096e7298417089c387360e423f2c9c30fca22ea583c23f02b524f61238b068bbb0edc066833c81d330340748c0a870b252c1c2440f8a1e123c25785dd078e103c1ca43d587aa1a646068c0b12ea36bc6d8868112792dc61e282fc8fd71fac3324b6f8fae22f4331462b8c561b8a589cc0b01d703ac589480b8df60c8c534880a8477215c137823a96d70a4452246958d2a16b20afc15f022210321bdc57f06f520f641e897e96bb171c7394b57828a0edc1c4436f80760dba458cdaf116236c259dc5ad16761a565a2869496a3361452d8a5d1b360bb457e4a1b9b5e36c43118a1a8ca7194c32745238a461042595ca5518fe20bc2d4496598d6294c52a8c7f105e2d5a46bcad912ca235a016c02d14ad2ca66d18b588f0b0fe43c2414b9642298a016c14b14b200b45168a62960b05141d64a2d896a252c2ef83850de6215c516414b94b200b45828b2b005a2964529814b0df22ca2595c7c714c12ca625a85df14c62c844a6885710be2974259814314a90eae39689f9075601c20a5ca65005a29645828a53096a298c4df882d165629840a58a5509662a7c52e80ff10ae26cc590894d0dfa2da414186fd12ee129429d82f501f224b43128ac70bda27bc1db80970f6a03641a0805101ca03440fe8a6f106e0d8432f414b8de62ca42ef8b21029608ac0a14b4f8ab626ca595c4b5028a298417a83870e922ca452a8a9f01fe17c2594c6f30fde177c59083ad04562c4642f8976960b12d41fc8a63137e26cc42b8a5d09662954379857895830edc5a8435986b20d84537483785c202f41a047c794ca14ac3e342cf859e177a3c2c38514c5166e1db86b4898729842f88472886b341c1d3423b8986145a0b8ce7b116e39f2016ca63005a22fc52b402d94c20edc5308a59096a294c531817116421bf437c802d153e14ac52d823b000225b412482fd086a2afc35a859b04b108ee52b86fb0df22a7c19188bd050610d411d45058e961f5c3324435953e09b444f86b50b3505c653083b714b200b4529826f09662974530886510c610d42828131026605c40b987851246295a3c2c2f516061ad448f4505886a294c137802d0966297452d8a5910ca218c5318a5714c20bd454f84b512ee25243f487f3157e1ad43a48b5514c22afc3c282590be22b0404a808502f2) (q (ReplayFast.packedGroup 6 0x22c603684b50eea298c01685510f16297443e8a5b14c21f1c1fb83f51705225609186ad07a521f64df8857136521463138ad29033188457444fb9196232419184fa8947232c4648323094500b6036802d14c51dd625581488b1727e40ac406d8292295c25a8a590eea29943e48b1d0966366452e8e6b1192232c19188c51bda385c53089d71d1a1d7c75c8a53105e333463588d3055e298c72c8a2d12962c8452d8d85136218441378a8700b226dc4de8a29145e0a1c5f28a750d1a2d9c55f8b4d07c233e44b087491bae162c2b48413116239ec03647c994ae22fc53147758956052227dc9f51351128e4fa85de88332c6c535437d9b7a1b420f4ce171cb237b46c28d8d02fa1b4436986dd1b46298c5308697077207a473d817108361064038837d14e50e1642b838488e329fc2e8860e8773363c0be8da30da20ee449d42b18c1e167c15843b996b2235456c42cf8b8a3612158c5d114fd09c64cb8616829729746cc85c515f905263e48c6b11a631f46438a55199a295c157800b14a612d452c87ef1736154416780f908e21d843af874b0eb61d7465c8cc519b61afc40c86f30292150c53041499d1a052c530826f045229a402c897714b6361452e8d9b19f209c40a482ed07721b1c1588987086a05d436785cb097a1dd473584fb1b4e33945968dbd1b1a1b445ca8b8714c2385c65c88510b9e385c5308a5b1cb21b5436e8a5d09463aec295889508260fdc2d948519d762cc42cd852b10a116ce73d85f110fa16cc6eb489594ba2a045a3889488e3295452b8a0714b10b3e3e48b9b0aa2295c52c82cf08e21d7c4d78a6104c6261c3e383f7169926be52c847114c2297452b8a550eba1d6c3af87c707f22b4437985808b47204c45085a288e3295452b8a590fde2822167ca5908e20b3c52d87c9173615444d74b9f94d2107c14385f093d317c44f449af94aa12a437984b50a560d9c1fc83f707ea298c4df89af04de130a2b7c8bd15d111c61678a5b0f922e6c2a88a5914aa29742958367096a2b4437983f90add0b3e52d87c91736295452b8a590fde12d44fb88cb119227d43c682cf075a0514238833686c3380c1b08006973b05143444b9b8f9229944658a5514b223243c68a570ebe1fbc4a44b99948a0a3c51e4b3d94b624b42c384ba9033205459e881916cd2e5e58182588f931f245328b9696a3296c42b81968f93295c52a8a590ebe281a27dccb9199a295c56a87c909f52cf66788b3d16a12e5e0168a6292570cd44954b9594ba366c1768b2887c30f8428742ff84e60bfa216c08704b10d4e21688e905c20d4a0e8c5ed142220b4496842d05c220b4508852d0bda025c56d835311d1055e0e8815696a333c440a88a116a12e4e34c869714fe2e4649a800315990f1e04a834086a70d4c1a04395878e0e5235cca570fde1d2c35c4b13962630322d5c5ab14311a4e6668be514ea172c0d1869114ae1a4c5c48380971f382c1ec4b8d8e660f625c5c1bd0376055a5c4c8410afd2dae3f38da68f772dac51e46b994ae1ae43c987ba87cb0f944954aef95de131232fc5f30cbd2d96606803918151f362f9890d11d11dc66cd8a5d1b1e0b7c6d18d8305da2d62016c46100590f4e3a587cd0ee10ed61da83d2889f29643a587ef089d2d460d08b66968f1c4434a8b50968717b421647bb898a2bbc3dd4945928a2cb2569c92d0b0e23d225fc7af15a612fa277cad309dd140604785009677253454d4b2785a6172a579cda7159f36f456b49e785d6143e1cd838a89db0bd427644bf85d612fa27dcaaf168633b40d1800516c9123e7308e6f1d0e152428783b5091e0f4a115ca5510c6016444789e6805b00b427d822b14b113ee27d894b14b200b4508890514ad08ae25a822b169e2bac52b4ac7929e1d6c34f86b7139929263a58a4889db14ac27647b196b22b6431186970f6229fa27dca61158e0fd41fb8a5b01de294c56780ef14c2296456383f507ee0fe452d86f309f6130a567ca55157e10045a64ac781de1f1c5304a8194b6098c1cf81a911122d1a077c46f01dd28ce7308e6f1d0e152428783c7072a123e540848f1d061c2e72c870a93e3360c16f49e385ca02f41a1493b970e2c9a445cdfb1c1d1c4664881a519250b7e2d88b5915b217146cd869681df298c0778a5905be00b2307ccb9199a16b2263c74b140d0f56519860e85bf12d41158b4f15d6295a115c9bf0bbe26b4115885f16d22bac52b41e99cb22b645c38df91c1e264c48c8e7311161c0c4bf869d1c160f1c6fa83951bc61a9c34c85491b62188c74282df12dd06a629084ff09e103be52c802d035203bc0f486f314aa12cc52e8a5715d60e6453141e98fae0514331874b14ad03be52c802d14c603bc3798a55096629741cc8aeb14ad03be52b8a61159212d40a5826f14b206a40168aeb01de016414385f107ea1d22077ca5314b206a40a2854b005a12d40a5826f14c20ddc15580ef159214ec52d8cb91d1a03e46358a5d0966261c1dc82c714aa31f434685cb03d62ce45038ad50ebe33046668d9b1b0a33e463588d3055e002c65c8cc50d7e12bc52d8a5d05da1b3c66e893b086a12f46d38dbd0da2396470b8ac90a76294c53185cf19ae33b45968d8d1b462d645c386d50dba17c452d8a5d058a32e41fb810303d2173c20888950ac214345a88909167507a6263852103c6) (ReplayFast.packedGroup 6 0x39c0368a650452232c0e28d850ebe333463588d3055e05dc65c8cc519b6294c41781670d1a2d9c40a81dd097a281c4b28aaf000e33e459640079b1a05f467c81771972333407386b700da29944eb8a5d118a052452b84b514b200b41178a630956059c3af82291196071452d894b14a609bc5b18a0712ca1a446c28c6b11a60abc6628cdb105e1a345b388151982335c0ee84bd00161afc36381d9163a1844517886516d226f44db8e8d1cd6366475c800701ea252418b87e90ef215a40f440079b32295c0a484b514b2039c35b822900da00b453288cb038a36146c68da314a603e4137817713ae333463588d3055e32e46628cdb105e2974462822f14c612ac0b3868d16ce20542528cc119ae077425e800b0d7e1b1c0ec8b1d0ebe252c3088a2f10ca2da44de89b714b62d8c5268e8d1cd639646f68eb91c2e03cc73d8e7d0836104c22989690c8e001c3ff8b790ef61d640f4cce514fe07a2117ca65119608a419141dd99f210d20eccd9914ba1b3c3658daf1b62188c6d388ad097a24d40e1cced074d01b60a484b300d906f63d18a4303dd01b635b855101ce08a452c8a530292297442b886514b601b409b86fb06460fa41418a9f157e166c07f815682cf2f9453a406d9cb200b42a180e714ba215c6c28cf9199a31ac46982af02ee32e46628cdb14ae294c0a4882f14b21adc114886512ee2f9453a868d16ce205421a84bd00161afc2578d991b4e1b245038965155e2cb46c6817d0da2368c34889490402248c5fb8c7f14b63a3429d85511c2e09bc07c83b7094a01b434b8ad9170e059c46283e91d760a1c73581bd07ea104c2d941bd8a5612941db8a53157e1d240ec81570be206b41c8892b035213c40e9892082cf052452b8a590d6e039c529822914ba21944bb885714c62a7c52d8923157e252410085510b36076407f815702ce0a0c2ad8a3682cf295c52c802d0d6e039c0bb8e170a8633e465c8ccd14a608a452e886512ee215c5f28a75140e25943488149105e31ac3468b67155e2cb46cc85510a56248c52d8abf0b362a7c4a4820103b203fc0ab8ac108360edc5818167012a09bc3a485f118fe3a340de84e71256021c05481090a6e070c09741d9876e2afc0b981311606055a0bbc1490966295c35b80e714b21d2c11481770fae17dc5b7894914c6075e51386a515e2291a0bbc1d714c2294c0a481d901ce29744328a5b0d6e154452c81370df622d41f4817683b305240738857096629720ebca5914ae1d2c07386b7045205245328b1d11960c8c2598a5d10ca01643eb83290c22298c15686a50ef60ce20e2ca65096a12ac1918b170a3e26c2073c14909661adc3ba8551005a12d452c8a53029229746cc846f1d1a13ec0738a5b14c62c845308e17026e1bcc37d86fd07d22a7c0e286b7096a2964016877508de298c59086fb0dfa0fa40a48a6114a604dc0738a5b09f615440bb41c59972071424f89b307f2156c07f828302ae2afa0e2c14919f2294c4178c6b11a631fc6438b67199a2f9453a8965155e1a4459681bd805a33e40a48a57199a1adc2a880f90a760edc6c28d8d1b46294c4178c6b11a6321c5b382af198e336c40a8435097a05f452d87591cb214ac252800b0d7e12bc6d386c91bda3aec73580f31cf611b40b840f38da20ee4079893a82ef14ac54f83b7157e1ad407f81bd02ae06b4059892b03b2293a0abcb5f04b103ce53f8b5905ba07aa073c4b514b21dd435b802d08de13ec75d8e8d1b3229742a880f914a605244178ccd14ae31ac46982af001617145f2892d14ea1a345b38cc719b61afc40a815701ce127c0798959135a0fe411781dd026e1bcc37e832312ca0fa44bb828302ee298470b8aaf1bda0e9c67c83cf165a1b3c3f38da71b7a1b44531882d1cd62a7c29580ff06b222f41fc892d0b8a1f5c51388f50b1a39640e2893b16b2368c6c681d71b050d6665c86911cb2148c54f8e7b1cfa106c4ad845508ae114c1d583b702b621fc4718b6106b1148e1dc8a7f1082204c0eb8b5086b30d642b641d7850a2afc48f41c59cfa22444af81858f2a15ca0abca53029220bc6358be514ea1a345b38a57199a234c1578cc719b6205400586bf125a29742e284b514b21dd435b802d08de13ec75d8e8d1b32154407c8a6316fe2c8441689bf10fa39ac5308e17118e1d740bb8185026e1bcc1fc84a50a5614ec6f6896519f22abc21a8b2d079e1f9c36781c5171606f40ab8410838b32e43488e59038a294c73d8e7d0836115422983ab02b2165430b88750eb2075a0e2c3b914fe148c671884110262fdc0e28b5108061fc44bc88750c8619920ebc8a712dd07160d881c5082106f60eb81bd08211f2616987ad17ed148e635868d16ce234c1578cc719b6205400586bf086a0f3c6cc8da70d92297463f8965155e1a44596806d077113fe27f852280db29fc03684708eeb1adc53288c9119612d452c802d08de0c8c5908a628d6f00b407787c88a3f25544ab8b8486df12f457941f58a3e0dba036c1f5162500b60a484b30eea01b4016855114c61e2c35b88c5118e298425a8a5914ba21f452d88b100b20a1c3e383f5170522c646188c706462c8235bc14909661dd4036802d0aa2298c3c58a61096a29640a48a5314ba21f452d852b1162232c27d805904de0a1c55f8689076e130c2cd824500cd1a7e35b869f0ffd))) (q (q (ReplayFast.packedGroup 6 0x1bd637a8a5888632754218483f922a246c53847cd85622e2453f47b38a8629823ceca5d0952090c15b477b843208e209ec6e902790f7e706897e80c708b44e2402980c600a211ec25d07be08f451f477594aa04d4255886f0b1e1cde52a872d04ba04644704693830e062c396823f0ef519e652c87d10fd219920f1c1f703c50d0e55b82b880df01dc03783428b03297c488831a82931ac452a8c7f190e052222fccc114ae337440a430b803e0064049840706850c16182830a832b1cdc0ca8a54886709bc1c6435994b608b442784ba8597051422f42ab925e27aa154ca5d048e0ecc51d80950c71017e531805f1192232c1918a610f3a2314530875f14c6252c58e8a4d0cf22fdc16986b1055e002c1db8e5900be3a3446488cb0646385c6f689d70aea16ec4df849f14a631ac52d8d85105e1a3455f8b67198e1afc15485bb14a604640c388e10fde2522154c775003a0084002823f06ba21bc0b88ac102b621fc6eb8ccd015e02dc2198cdb023620540ab889f0d8e138415482ab1cd63ae45f2804307460b2c086869f0afe0f3455783a7097a0d6467c8b2c85970b4c35882af001631ac3468b67198e1afc3638e8d0b0222f463f896511ea2abc65c869305951dd63d988c514c20edc46488cb0646275c3af8071012609141a0807701b22c143f787748f671d6412e479d94ba091c04489fa8cf3232446583230ebe19e23c6c3b30f0b091c03846798fe22522062c67914c502261378263153a296a02fca61076e031452e847708f6119446488cb06461d7c3a889490fe2017c55a823f048a1dd400d801f02321e1202fc47708f623144eb8b1d0112017c00e8437087629344a58a6280bf232446583231292080423d88c513ae2c7402f804904ba01c4526894b14c51e1642588e08eeb298446488cb0646252410088c513ae017c01d804904ba024c1a0807701ae05142f882a512060a1c47e81fb14a622d402c88c0886f21fc4ff8a4c811304644708089086d017e2a2870b0e5a0974529805f0fb20a9406d470b81260d0403b80d2818b03144a58a62818b01fc58e8a61118a091c1d9847708f62af423289d70ebe1c2c526886900e200f443980c50ee91dee43f803c8eeb09740268b0b05851dc6520859a8ea31e345bb47218a922182319c2990c651c2e2a185668d970c8c4b946b78b22274438a46b594aa0604055872c8cc327044d54629925a1f321b0c3611c01188e3f68a9a8703275c5308381071609f42f84617914e267a2d6cccf0b5917f612c871d14a1179649680348b671e7438b414b9b06052a2b9c5fd0aa5103e1f7878485e30034178808b010906866488c930342294c2f18a551086103a2afc0970cc203422a8c75f0c1908c6118825e85471f7c50582a28a73298413b81f2870329841db8a7a834729d43588c8716ce172c0d18aaf197233341c0450b8032006c00e855e894329a44b6825a88eb16143858e82827304e4245847e80ff01fc13b8a6088df0ecc0268055066a21fa16cca6514221c6c2ed42d187460e2a162c2d9108d029e053850a82db05b4053c0a7056d07c652d88570a7107b610081f08143298420080f880ff298c16880a103da29841de805714ca12b412382c309420b1412383bd00ae1f6450884ad13ae232c46486e514ae1d7c4b986010b36258c2b98b57040211bc23a807e894322fc52b41ed814229945318a1103da0fe425085f914ad12860508a65119623243728a570fe21d7c2a841ed94c602840f680a114ca232c46486e514c628441238a570ebe11bc25042cb874e16ca050c0a10a862982050c0a1095a003c49c84c283cf0b1416581e68bc307fc1c14523847a0b1416142d194c6296c41689d1125a164425d8057078a0cca0f6c8bf14ad079e0f681e681772d643b882d101762b3453f451f8f66296a1f9ca5b125a260c52d416594ae25dc47f40f582ca18a2050c0a104ee2982050ca61095a015c29183f901ea29945318a110a3e295c2fc89d7078a028412383f3058617c414488b28a3f29945318a1107f2178453288cb14b6298c21f88b5048e147a2f0c5f914ad16ce25e83588a471b9c2914589925a164425d452394ae148c2c4459b8fb2104a2c4c0f5117e298a2b9c9490cc608040a285728a47295c291457391b2178406a45518fb22792291c0f514ca23244658b1d0ebe298c123846f117a240a28fc9fb14b627442c4806d14951286464875f0c5511be5208953149a241a21fca6313a21a8c4a9843e88db17c446c441b94ca1d7c4d24413917a198a207c19504b90ee605880a508650eae2f88390875329943aa85e486b336340be8da915ae1b246fc86d10db2128218bc75114c908d622b8b98845f2dec068413f84ba0f7c02682c281e704fc07941f1823a1c8419541ed83e207b412e422983561e220a4c149100a2d9a040c52b010107a63f4860083bb03e453041c592fa39ea0bbc235075103d61f780f514c2150c3e34167891610720a4c68d16ce20fc56a40f581ea2982007c52b001d04f66f687330e1e25fc1ec840e81eb0fbc07a40f9877a2ae207ac2f50a8609dc54886e70fb208b425683bd0716015c22f83a3016a02cc01386630ed2039c14482c3052e027423f80f3827a0962073ca5b0b22271c534861680db015c1de89fb11520b0a016c94b1209001e53081490966295c0a48a590d6e) (ReplayFast.packedGroup 6 0x91c1e283488ea304742e04615925a28844e787df0c291d3619488108e8b29941f785430f8d1cbe08f811302221ffc531461394b6184c32046f1828a0edc53d40438086296a371c3b708d910962128238808f011c12c460594ca22d44d04333826a181207cc0f906650f3640483cd14a515562fa86630cca295410080570656155409b8a528d97204c52b437986f2324415788d318d631a45518c928bfb2954529818f0e890e9652f82ab07490db652d804306d9074646581d0832b065452d41d78e9a075a0abc33502ad03ce07985fc8d431d4452c469f8d96296205dc0bb14b9166e2cd8a588adf15bc52c467d8256225232fc00d125508ae446822a8b672e0c530459d821e167201fc11f007d042e08588d484af095c2d942f1835a0bc2044c27701110a8e49982a28c2f185c52d4359843a0d6227fc4ff14c916ae37885aa82cf09940b345ef918e17ba25fc4bf14c9179e32f8a5e89db13b453245db93ce29822c9c7f11491131e2638a58835306a4532458b94ca184458f85da8ae7216c52b455f940229922a8ca5715de19f229ec2010abd13ae4b98a58837b1e9c0de44dd941e1f9217fc3f505fd11ee4638aea842f085c700447794c2150c13589e688c7007400c81a0844b008c00f81a081bb297c112834d138901ce06e80728813025c45743f192962a921ddc5e70ae50dc63978a5286d327c452d43258aa22992160ca5d127a091c160430f94ba0afc54482c084330864533402b8056295a177ce811d722b9a149ca53138e164426e403f94a60dfc4e3803e84730e741cb89f8842f380c4148324833729842a083bb072503e613b8a5c815b2964191875f028a1b8a053c04d0809024652c8a0706462524100858e810b2d2c52c403f8d42224a015c8d1119e2964191875f0056294c2cd803f14b21d7c46788d10056294c481814514c23a3413583b712a100fe52d84150d46298a015ca631d1a298452c88dd0ebe234446783231292295409a802b095608042cb858f014e231452f8b1f13ae252c01f83a3015a0e8c4a58e8d14b21d7c191894914aa04d401582010956163c3f487f304de09f413f826b14b62b740cd89d90be2096432d8a050c2203e40488b55010903e64238736815b0e2c2a18611080e283201fc94b1d1a237452a8135095629643af88d1119e0c8c4a482010b2e163c0538a61118a297c58f89d7042e252c07c8e8d11ba295409a8a590ebe2344467832312920804255858f014e1fa43f98a61118a297c58f89d7137e0a8c56e885713b2066c01f839b04d62afc1f085410a7a150c3088561140a283418c845d14e2211c116829f05261cdc43a83690b22162a01fce8d119e234452c832311ba1d7c4a4820110ae066c4a58add137e03e452a81350956165c2c787e90fe629844628a5f163e275c0ca80ad04720a3c39b803f10e60d341db8095047e14ac1a4421794b60e6c135838b0a8618442038a0c8057297413b802a832b189c3c7858709d503e674688dd14aa04d452c875f11a2233c1918949040212ac2c78a61118a297c4eb846908ca127c231848b0716296c53183a3129603e453088c514be02cc1db838c81f300ac56e88570336053410d8737051e08e407c8e8d04ea220c11140f991c602b646888cf0d3e11aa015c02b14b9029e52c875f11a2233c191894904023a3446e8a55095629844628a5f163e275c05681350b1e03e439b80a708d21194231848b0436296c5cf819b01160532056ca590ebe0c8c5308e8d14a6240c2cd82870116023438e8195015a11ec1db82ca83370a1c184825b117a00ec3c7414d94aa04d412c85fd00a205342a240f9811a297a053c08b014e252c53140a79d1a2954255813514b21d7c19189490402163c39b85970fd21fcc531803f050e0c24177810304b6166c45e803b14ba21942a588c0807f085c4df8e8d14c21c7409a803f07460e6c15180f907360e8c746871d0956150c23b83710c22086c50282590bfa01442ca81f1014d03e630283ef07e218442fe80f9140a1654187403f9d1a298438e81350716150c23b86110436282c50282590bfa0eac01f859514ba066c0f842179d1a298438e8a5b07362afc1f0822504b211dc10b430f83e229720cdcadd13b2196a0caca611d1a11941db82ca815b294c3ec8e8d14aa12ac53189c10d4614d418784090c36047452d859311c20e6c0ca80ad0335153e29e854e91eb23543ff484794be298c4a5884713fa0c7246eca590ebe2344467875083b707bc08481da8473296c201885716021f1210dc21b0471184e56f861283370974396819b061d144e52f851306d2237235bc6a3023a1adc0c788e091c7296c2c38a5d10be0c8c46a8a63129626fc27589b491ab217c1918a189033206452c48b183fa037c10443ab94c20ef41d548a983da226e550817a88db05141c8402b94aa08043f882ef077a015c015879d08d921ce52d8a6514b20a8c4a5875f1462218430888cf11a223ac47b8a050646252456e87e90fe6276453881f108ba161c2c682b50c8a11ac413867f0d3e097a430c86114c90d0e52e84b300ae0d0c51d486992962ab20a4c14913d91aae52986db0d55218620d8b231139213e4ce825887c30f84530433394ba0ecc19948118dce2042425ce851ce624644c9832f1c1d211e2b0850d0c21210e1008a59113625222b1c9bf0ac5)) (q (ReplayFast.packedGroup 6 0xdfe4fa8a5308de0dfc3d98a5d14b216ec531437f86fe294c4fb88cb1192135c3448a5b087d135e0a2890286ff294c4fb88cb11920dfc2cd44718b5211c2237ca5313ea27dc46588c913ae145c52986b314b6231446488cb13ee27d42c88a6109c2135c3d98a5912061b9425187d9117a271c4a484b50ab20204143871908de295228bc517028a240a237c5bf048e11bc3b246b394c2098c1d98a5313ea27dc46588c913ae1acc16584e109ae296437288bd048e295c51c86a314c51ace52989f711962324481402793ae232446589f514ba29841d989f7004e09dc1658902804f296c52e8a6107661acc1378a690596009a28bca610766202428b838904de1acc52d414b8296296a3d8cd991b4629743d888d71b0522a63ea8afa8cff228c33f864485e3004c178461d94aa080408e88a88b5b1fbc04245299022296a238c4710b590e0e30e8a5a83ff07fc294853f07052796530853b073a0e3a2e4c97501d217242bf49d587460e3a4d7c26f10ae230452d49a996fa29824d3ca5f05c203724d2ca2715ed157e53288c51462157a2aec52b0ab926861008550933f296c2c681630c991cf652c8621092d06762c8819c8e7739ec73e898b08aa324464984630e7a25bc529873b105e295246bcb9511ae2d62314c3e90c5110b619a842c933b024c03780d8932f29544fc813511c11cbe286830f8f660fbc27c4297877a09bc1208b09061e04344ab8a350e5e0a5c52d88570bbe12d44fd4297852e0a641b8430f84de29a402c8a5b05120c3a433c76116aa295c00086a08ecb15d44d5826f066118fe53288d110c10d163b283448a9f07fc41b4519863a0c6c1d1822d0c7d07e628c81f9073a153a23fc26b0a8611fa0f0c0150026078200fc1350046007c00d84ab0e6d195643386548efb298c352877c930f303460589750d021fda4c1c4b500762264198497d8ebe1bcc3f78948872309bc1c847a38f46295a119c2e5046525e625a84ab164125ce55f82589137226c195496987fa0fec2f849638c720772198ca5d07660cc24afc9a714b509c652d850d14c626fc1388a5e92b7252c5314959929615d248dca5d077a246a4a9ca5518fa178c499493b88be10d2106c9bf103e083201bca5b15ca00da3e5c3a30f95244e09a89128bcb296c2c887d907e6179453446378c6e294a36fc7d30fbe29c21f3c017002229941fa83e68d9b1b7c53140a381463802114c3f704511b2636486cd1526369a2eac52b0ba908de6788ccd19b502be11b8a67015e056a2e5ca750b950c861908be514e919be305893f0cdd0fb61f6836691fb1f5c2fb8a270cf9229e3b08b368e2f1d8433242bb8a7614fc5374257914a228c12b82bb0e2d21264248a5a9083296c420881310910c864f6832112ca295c3b08b369093100c5808848854f23f415346178c2e229c2c688fc889f113c52b40a5814a02bc1a34933990e2d9a497ccf908690c8667c8b328163297c12e8407047e0c84058803c801f12cc007492b99b633c245dc0e9167d144652e8d990b8a2ca215fca5d057e0ae425a85108e830c8c5348a9c8e7b1d0439e46598bee196215bc03b04de091c1d984b3111e0ada30dc7df117516de13b861a892b270424a451184de099459043a5952a2932119c52b0b6d05de2888a648197032c11981770749132625a84ad0991248617082f505f222fc52f491f843a055a476c45d141622ea31bc041031618da30cc19311da186424f8370923729741218a3a91ff23fc52a41c994c6253c0e486688a3b1474529491194ae1fc43058206920f295402b8a55023623fe259832a9127161c42dcae314b5213e53489aa8e5300ec25a8729065520fe42d8a64814720fc701402f814600bc12c484594be101c2c0440b925a102a3ceca530dca274435788928ec7201c52a47478dfa187a30dc3b30ce114762c8861a891b161c4d3445b932625fc1ed8746860b096c3f685aa82cf024439b40ff93ee275c3d98a6104ee0ef452c82cb071629e41d180b3016a14741828763083a294c0b38a6308b617c408d80fe860b0c1452a445b94b6015c25683bd04ee090c4c3879d00da08b415a441d94b21b9c22d430593ae1ecc52c8a61077a09dc16589f70bea1f645298b390f66275c530827707160e8c40480b3016a14741e289f70a56091c27c830511fe12a428e827702ce10744fd8a5b091a298c42b806d056a1764116881f0b0e211442748ff94aa2cdc52b430591a2232c1828a5e91fb2c3c2ec48e38e0628ca3d8cb590f6236c246ec7c912c9076e1a681db080d23563f78a568a2314ac288483396aa0fec1b345898b12296a370ca590eaa1f5446588c90dca180435788330b36254c370877714ad110e529859108851cf639e8ab30341216e4a5885a918f11640018216918329841db8b728827104c52c42f38232097213ec27d05e60b2a456c71b15492256235890490eb14ac172886e90e7299446482d8808b09fc0224033812a00ca42dca130b15212e2ad8adc827309ac09c4847828a29841c683b6875f0ebc1cb8a7a9013298413b8516900f29741e2824714751f9652e88a7100d093653186af13820932112c22505b50f766f08dfb0db21b74374884b07b91ec65ac87b1115a36ba3d3c97f065e382a2bdca65129615ea3c7ca310f1d13ce4318b3a89df299427784f28f1f23144a58b2e8693) (ReplayFast.packedGroup 6 0xd6e3968b0706ab1cb41aa835b13f117be52a819111c105d602b81748b8314ac1238b708b5b0b942958b550e5d141e532852b0a0d110e3f184428b57172c5a2418194aa060420281190092101a2d4cccd16891676311825a8b031cd452f42d385a62d9c56a8a1f164d106652f882d144e10642fd413d8d7a04f20b3c00b08c21afc04e8166806f213401b43a181fe0e822bccdbf15ad15666df8b868a3336fc36845179b7a2e1a27dc7e70d9112f63f38da8894712f436443a799de0e9a24fccef16590de61bc8cc6855f0abc6624461855e331a005c2af00150f361e6869088970f34661442d94ea1a32205ca750d610b4e169868c87fb160428c43fb8af21d921f8c5f108590e4600a891e87032a7c52e8331023618e21bfc0150a2d0dd64198a6480f301e452c4345925219fa19bc6f30b5907fe1e481fe865b269452f42f792262952153c2a714b50aee2058a5a852f0454439427d84fa298205dc0bb0c5d0436086859c84f70fc4532427191522962106c20d14b5090617b81e08393232c1a2401f803e2952022c0b50089042e087810a807f044c01f417d90b216aa0a4c74f0bdd01e631388f0804f33e463f837914ae333401387c9065a052403c40e5913e230204ccc7f06f20c4404c8cf9065a10d452b88dd01c905ce468827a827b1afc09e416f90ae1e0a0b3c435065904f649d832c80f301e421a41399182297a07fc2d30d6103c62ad85ba81cb331c6618a8c81af252c2dd40a987de0cca04eca57199a174449540998016331c35f408388d6227203cccc719b62052033ca590fe22062013cccd14ae002c36186bf0ba232e46624013802629544fb88cb11921a8452b40138026296458e89f50749004e00981ab118a0dfc2ac80270f662324465801309d204d44fb8a6113ae0e0403380b50be20dd443380af14ae01e4255802680f311bc0b3406794c21e442394013804e1ecc1bf80ff14ba232c4eb8067050e0ff445a84f90026296c49687ed14b6161c138406794c2156401387b307021c64462837f13ee232c46489d700ce0edc13f83750e3a267404a80a914ae1a8400f4067866e130c05a83fb015e11bc013837f13ee232c46481350956295c59b816680270ff400b80130f6629842308138804f29644fb88cb11920c8c07888c911962c744fb89f5074a009c3508a56804f23145308559076e0dfc4eb8027133a01c41228296804f27d425188c911960c8c2ba8a63137e296c38c837f13ae0e4c01384e107ea2d32013c8cb06fe1c6425188c90646298c1c9802718d6234c157855917ee0b4c4f68cc712ca330c546800b0d7e27d42ba89bf1b0a1b1c4628a5b19f210d425e86c914c22afc4db89bd1cd6019c6cc8c7f105e3a341db89f313ee385c6f68b1d13ae0e44041897902e6295c02c8b03158e055c12c87b5045a027410e87fd012e0d1c6eb8ccd155e39642488b2d1b1a05f46d18ad71bf21b6436e8079199a2fdc001801b01d208442b58e0f16b2264c6f089191bea39cc705870312fe28cc384869b0d321a5c5f282b080f305c445b80790cd2072467186a50b8219ec65c87f30fd21a4453f88d70d2e04f434c833b0f4a286a041ca61076e1a4c46982af198e330c5468cf9086a12f46d3800b0d7e1b1c3648abf1cd631fc4178e8d17ee385c6f68083003603a402482410ad62c0c0bd87fd123e36f452b8ccd155e39643598dd70da22b5c59687f30fd237e46c685690db2383c6d186dd13262d6448c8de11ce637d43818e0b12fe28cc384869b0d321a5c5f282b08107298455f83b7010604640b7825d160602940ab408394c20edc55f880d14ae10e405582970b66096412e84e7099e025432f80830132114422580d70682023c07282bb1292078c5b787d703ad0e4646289d714c20edc1bf869311961c6425188c90646298c1c989f7163a151402484fb009223144eb8a61076e0dfc34989f50946232446583230aea26fc52d8abf093e009c4fb8b1d12f209bc2d48015048a1ff43a487b5086e03040418633072116a6530897906fe0edc01389d7052e0e440ac8299000d13ee2cb8737047e10dc01e40f194aa03c44a4446f876e267404980b30f690e4e143811b02620fdc02c89790d690a5e11485f084830edc2c78049026204cc5cb406793ea128c46488cb064615d43b1855914c2231400789d7076e1c6402b806f16060dfc1318abf04b2090403384e1015e0c1c25986ba80cf1c645308559076e015c581837f157e232c4648323001e096412089f708de295c1fa801713ae231453083b704c60e4c34481fb06fe2afc02b88c911960c8c01389f700ce0a5c14485a909f51d8e52d89bf14c51aee08c813e8b5312d416144a394c229642518a5b14ba098c4038a5712fa2952251c8c514c227cc4fb88cb1192275c25184b514ba0edc295824714ae0cf404b874114aa1fbc2e0811d0d7616a42ae406f812601bc069474194ba003c154471993ee232c464820114b20c8c4a446b38846200c3a8455994b227dc46588c9064615622d4c3ef0e82298a2acc9490fe2295a28bc7310e9111be5ce8662804f27d44fb8a61119623244eb80270a2e11bc21f451794b629644818b570f6616ec531402788de043452b89f71196232428b8a5b004e1ecc52c86a10e9a295413788068a2f298452e82630d421d8a237c9f71196232452c86e50b35))))) (q (q (q (ReplayFast.packedGroup 6 0x2645318039107e09ec532894b142618443928a5b14c20edc10082f90a6201bc58187d70686034c4a586e70b761b8415284790271034e52980b114be21bc3968545026e04c415280e481631f5c2fb88c911960c8c52b81d7082500e609680ff0dce294c09b87c10132298429f8543007608041db8b0314c61c943eb82cb0a8a295c3f980dd137e215c01c85eb06462d3c000881f11021ca4309811b12e500e601d853b0a7e063452f83b714ae061c0c581890a562c0c16585430fae0d3c0b080d30e5a001411f850d007214ac17a80b506ee1cc4058403981b603b434080eb062a097c150803d0cfa0fe451187970071037652981870316297c17a803b04020edc3928a5b03ea0e6c06e808f063e2114070850281bb00ec32b80d301ba1cb2096c0ff028e0264530853f0a7600ec1008a630e4a1b9c529813705ea0edc58182cb0a56151452b812d0e160d6a096c6fb08f60fa41cc40ff813229842a18a630e4a08043eb803b054a198c31386250ab603fc53187d70132298433186270c4a156c01d8a5704020edc15288d90a862c0c39285f7144e075c5b780010396296c0968abf04b20b2c1d28392825b294c2dd82ca81ff297c07f8a61076e236458182cb07f614ac4df839301ca296a07fca530cb2198452d826f1181026604c87f114ad0266530820100760edc581815114ca026416540e392ea15aa04cc12d1bb2038c39286e70132069c6c18cf918fe2fdc07f8c870cd20de40c18a63061220bc6358b2716922a3421a84a309221f0409b803b0402297c0a88e590b8a215c75d8a65137e298470b8e6b0a8a05dc0c58e8d14ae1fa43f98335128a3634127820b16b2368c6cc87c71132103a071c72500761f5c0c18a63137e038c33143359cf639f40e2896f1312196c3cf417794c20b840bb4151830629843eb80f914c6060c392812d0076215c4a58309137e298410080e3096e1a5c08c8a5702a204dc09a83fa82a3284c4a583a5061229841db8a5f05c208042c7815107950c2652986af08290ade13b852881f3297401d8201076e2c0c39280f907020adc18484b314a6155445c881086130edc581836d0d622332165c33514b9069e5308183025a297c287826b14c609a4136803b0fae080439282e116ae0edc581889f0b6a202457d8a2d0d31060e0c187f114ad060e0968a5f14b62984392820100760edc2878b0304d209b444f8201076e297c1cd82e116ae1f5c2da8a6314ae0374404815115f61c2c3318a530e5a04dc0c141518fae284c0b9802d119e1a7a096c6d1125a04b457a865d0bd104b6368892d0bee298439282010fae00ec1db8b0314c626fc071815105961a4c16586d1125a00ec3928a63137e038c4168a2714c20edc3eb894b0bd2221452b88fd0f1e1de40e883390d4a29a442d81a7025a0c22349ca6505ea14ac1a78a5711fa1a4c05a873106cd1a4e1db80db01a21a043e28740866b201c0078638861322d44cc42cb8076080453086d10e4a298c4df80e30f42294c1db8b030fae0d0c55f88570596298455f83b70e4a080401d894b096e1a5c08d8a57066a1a4a165ca6505ea14ac398836681c7298410083b71606189c31287c10ab6295c1fd892106121c7416540d38126038c06946d194c208043eb803b14b6298c52b87f112422d5c1db8b03071202d43688a530d262994295873106cd07d609681f48d271fc45138725040200ec3c7894b0cc61c2c5268137028e1bec2a286050e621a4a368c2710f8e1cc453246bb828a189c31289a90d122dd2127c4bd0da1069e0d3824e88e729842a184728a1f2984170850e87bb1ba444d420b94be37641ee42038416080a32cca530d5e1aea27bc52b0ee90db652e838111fd05460b081510cb10d0e52e8247068505de5328177154e0db20fac15103e90ec60c3818b15520f2a1b6ca650a560fbc27b40e1812603841d880d283eb07d41b648b794ba091c1e28342915b04dc2a248a98fde14f40288a548f7f0c8c3df89ee913b0edc53046f590aa1bd2112c3cd14fe361452d8afd044a0efa442c5670026280a33fc67f1cbd15e656788850af1226e48e872090e732e434648678a4e14845374859915a2992426cac1157e1cc2419c6fb1355205604e8cb908bd20362b084ee8cb31f5c32c4175807605d2404ca6516aa12fa401ca610a8620223f6c5cb168a29fc6cc8a5d15fa261c1df420394b6067410147eb812a05e23f3c69b0fc70ac40a547138b8e39cc47145238966015c1de85228deb207c389414182821bd452a47c9925a2b6a2b9c6750ae6187433d448b94a604d424587588f0b39ec4c48e7c88ff122c23f47659bda1cca3b1c52b0f091d3e532846b10c11cd651e8a1b14b60bb452e456b948a15ac4b5472f94ba09dc403471994ca233c44e451986fa1b2428c47078c421f4c3f5436594be27e411c831d86ca0c72376c42d12a631aa36cc65f14c11b4656785790d932a4c6d142bd857a2aec15c46bd8cc2298a02eca5f11962d0a018c05d00611aee52989d10a391ad637689428d67044c08a87690b351ac652e8017002a18e448d4595911a220c320452984de098c29440438b2a010a34cc69714a510b62168b6715aa287c2e5469791362952348c74b0e0d1a3634785a9093d19fe4bf88c71c1519a65b3880505a5197e1d9826316e518ce5a288050799188e25a84ad1361) (q (ReplayFast.packedGroup 6 0x104465869e800f298c52b87ad14be298413d85fb03ea001c52d4041919217dc3eb87550c4e189445a832303ae180201ec9870b79007652e801d01ae298a00ec01d1296298a019c89d142e1f5c3aa856f0d3e0a0c29688cb012e1e0440b83a9045222bc05a88a8803b295c00e87f11031007600e8a5f065e37b46ec8d9914ba00cc52d85c514ae17446668c6b11a6002c3618d8302de0c44230809d0d8e1b3c24886d318fe294c4178bf7164e2d2466b81c314da2b3c6fc8e0f007a3ae46cc8e8d1bda33e44a28d8d1b462d643e18e1708b500f652e8a530066296c01e813701da298a01ec01d14be21d4531801d14be0cbc6f68dd91b3229740198a5b0b8a295c2e88ccd18d6234c00586c31b0605bc1888461013a1b1c36784910da6294c4178c7f17ee2c9c5a48cd7038629b45678df91c1e33e44a28d8d1b462d643e183d907b6298417083b706a239ac7468a2d1c2e1cdc4bf80e90b8e39cc3818a3317ca1f9c384403394ae00cc3f88818806731ac4698bf705a6118404e801d14be0cbc6ec8a53105e1f5c7358d9914ba295c3aa8e8d1bda33e42638167086a31fc5938b49128a13ec5b5849105961b4c6fc8e0f14c20b841cd83b706a239641e18e17132624647398703007a0c7c09b81310402198c0a286e3113e025401981711d0a1c841788eb8807b007452f832f1bda376463588d317ee0b4c230809d19f210d40b38a53105e295c2638c7f164e2d244a284fb09221b4c52e8d9916d60b2c6fc8e0f1cb20f0c5318e17132624647358e730e0629841db82e106a21d545098a4d10de1cb43eb8e8d0192007452f832f1bda376463588d317ee0b4c230809d19f210d40b38a53105e295c2638c7f164e2d244a284fb09221b4c52e8d9916d60b2c6fc8e0f1cb20f0c5318e17132624647358e730e0629841708755142629344378abf0fae00f40208a5314be0edc170835110de1cb43eb8755016605ac2a280c1045222ba020ca5f076e0b841a88a57098e294c4f288c107121384273853f0082175439b8117094a227c04a80d9013620da064ceb90e423a140b880490a8a05ac020ca5f1182385c5298cf918d62fdc169882f14ae131c63f8b27169225141978dd91b3233347468ded003203a45f2859f0562363c3d887c312fe28cc384869b15fa36141428758807b294c52f83b705c20d44437872d157e057401e83b705c20d44437872d016605ac2a280490182175408088ae807b057452983b714be0b844f288c10712133c29f803d14be294c31b804909260a042a285b903fa02f201ec1090ba9007652b801d0fe2206200eca570eaa285c4428a2f14522974529882f18d62fdc5f2800714b6215c3cb816f18fe297452d85c51b32360c52b85d1199a0b4c26e8b650896335c2cf8b811b1a368c5ac8ded11a6118404e83a714da145c6fc870f00161b0c36386cf06fa1b5c49687d70eaa3a3467c82b102961ccc70b8a6308b60e144df80ed10023ae447688790026258431280c8800f29845298abf0eaa285c52685f70fae295c2638a63000e0edc50b823f0eaa29343eb899d012602cc0a288af0cc60a1c37e82290c09001e003801d14c22afc1db8a17047e1d5444287d70df61bf409b8605116a00f437e86fb116a1f043c087bf039e06ec1148001022100f6561856f0712218c27084e70079007630088430cc6075c31386250d7622f4302839309ce00040e78110800f295c2638a6114a62afc1db8755142e293444285f70fae07a452b8a17047e1d545268a530df61bf409b801d0c0a2a0c02080070a6e09720f4c1e90c02256442186630bae075c3138625117a249c30288b5072600044118259012a0d4a088c24104b1007650b823f0eaa221452987d70df61bf409b8605116a0074396815d02be044441183390ef215ba11fc2f505f217e20afcaab02bd032637d8aca814b177406485448047363c6d188d6800f294c1db8023014a08fc003887f109a10ea1a7c2cf151d07a63e881e886870b841db83ca866b0e0418342fd9382252c1fd403d8002284c40b896d04920bf412c81030f0d00765098817076e0074011823f10ea10dc01e85fb109a296a18fc13712910c5667287a319c5008601180210ad5048e09081230e6904ae094812b0e69006600c801b0ad50bce100843c85972b3c167803a85431c6c2af424f94ca1d5441f424d9b060da42d88558846f1d944bf422194be37641978a7c83f707ec30c420b88c208dc49741f594ba170416541a794fe052a0c6c87711022c820c2c4ab07de06120c4c88f113226ca0c2c13508fd03d63a587d714a603d4357818481eb298c52986e713821abc12680f4830f07f42a741838df618120bbc26b0a1d05862c8870104421b920a0c141026a19620a8c5b714c1051e56f87f482731d4c37d8600807300e43a58a56825b0234289836481ff198c4d580f98c4e18942ad4069877a18e4059806881db215c54e40eb802e005444f83e081a324a445185d880d301a4068406180c20bca072c1450cc503864df855b135503763bb863081b70ca404140d38b7623cc20e894d117902c629383c10bc1026629e87bc80df2dac2bc403b9b1a093a01cc0390fe2295a01cca6301320c244df8a61076e00ec01c883f040209ec17c8a651296284c308853100de1c943eb80f90162297c43787750e5a22b42ba40998076) (ReplayFast.packedGroup 6 0x14641d8c5c50af90ea67358e851d0e39ec73e88311cde115c33f43538dba0d4a1d0c7f307a90e66100860086ff18bc1bf439389661f721c8c32f06731b5444583c306710cde140833687130bf41ca4385900a24ca1c0c27107290dfe6f0837886db09ec1b64379854a37d436e82b906f1075e169880503ad0de6374899316290db61b683b4861b0a04186432d82760cb21bbc62502e50d8e13d899306c60ed21b7ce85072a0db62a4827086c71f8413843538ff20ce2167cd9914ba1b3c16784a286731ba44c9828102760cde1ca832d9d0a0bf2186c3b505fb152413e42fb8b5e383418642f99c160f5a178c5c70dd50b662e38e748597246437542b99bf63842152cdf90dad0a5e6fc8e108017002c361428580161afa140ceb90d3909fe75c86a884fb3ae4353427b9d761a72138cebb0d4d0956047855283a3074452e400d801a0f9209cc13914b1005e00b839082bf057c530413182622952068c0d114b5094e30b8a5a816314fc058423f8f92297a112c6b314b1087e1318522842b0bec1bf41f98e0e29620fac33714b107a624481f8821f043c14b410d90ca0432037c06f0135045e3f88621022d03ae13680ea83af0e845b341d18fba0ae428482c4838b11444444199805a1bec37e846a826304c408d88e08183296c6c180c0830b1f9431d418389ea18743004177838a1e14480893082c31cec5a240098fe600220afc2631385045e2d086730cdd00f65ac803d11ad03fe0118de081eb360c52d8a5d1b3217141b740c19b1a1442022c1fd0a2901061e485e0800f030402080070c4a09c2003ca61000e011452f85f70182298c02086e10f92296c135875501ea0514313847305b103d60608271008101160228a5680f305dc530404594c20b840208a63000e1cbc02280790c4a1bc41cd805f0f3a296a03cc04104e2030202fc3a30736066442a8a5a808b010434880c10eaa01e453082e1076e0d445318a13000e09c40a286250de21c6c1d1839b149a03d452d877510b208040b088428083001c529813514c629841db84ab0182017c53080c100820514312862714c61c6c00382e10de20e8c1cd839d14a60edc1cb83b10089017e52f80ff028a189c312805f0eaa298c5098a5f0e3622142fb87d70bf624b44168615065a16044eb836304aa1df435286cd04a60ce41f589cb03720854109825f131e163434189910c9a14cc10f84990f71017e52d818510b21a2402f8a5681ff297c0608a610eaa1f5c00380ff14b6061433188ab0dfa060a07fca5f0bee298c50983b70eaa1f5c2fd8851125a0cb40e888b50ca61c6c3be86a504a60f4c52b40f594c20edc3d9847304fa09fc2d6404585c2298c5098755149a21bc52d83b706a2001c52981350e5e12ac24088e10e6e295c08d8091008a0004106881f04b2010c04a815f037605e2020ca6105c20edc1a8800714a6030453187550fae17d4332820100821dd4298857b14ad03065308745000d02de3458633034d0106172835109ed001e52b800714ca14ac06082470966003c02086e70faa1d2c5308057078a07d42e082f50f1a21b431c82c3016e03d437389c710ae03fc53140f594b6045c0eb813f14be10c41fc8a63144e03d20ebca61054a197a0cbcded032d073e4a681ca832f1c3c0b58df882df37b436b86d31bf20cbc6eb803a82d7145c364855882cf200431c806c825330343428c0a808301040038a6503ea2982020c0c114ae1d2c529800714ca003c25982470a5617043eb8995166e245c0b3824709660f1402081450c4e189436c89af14c2296c31c844100da298c15a812901c1059e52f8a610c72045c52d892d00da20045314129903e0c8a08bc52b122e015c1e284b3048e17040078639058602dc3b1884d010204fa088c6f313c22c82080c0b30fd5034e6068c0b01d21a143ed403d97ee00f2060ca630182295c52e874b01a503065318101065e030452d89bf1b3233e46668a570ba231ac469800b0d86360c2578a5d0b8a1b3c42b800714a620bc3a58ebb1d1a37b459b87ad18fe0c445fb8b2708c22d2404e8945086a2dac6c6837d1b461b4c5ac85591bf2383c70b845b0f861ccc47e8197029604a453f857f17ca167a080c0c114b629742e28d83000e295c3a58e8d14be375c70b8d9919f2333452b85d118d6234c00586c3095e1b3c2488a53105e39ac75d8b370f5a31fc1888bf7164e11845a4809d128a10d46c6809b1b462d6459840c194a629840038a6501822afc11480eb020202cc1c385f10e621d5a080c8c104d2227c5aa87ea81d703ac40440c194ae1d2c52f8e171bae33e463588d317ca10b4230809d086a059c0038a6514c20bd4529882f0a5639ac6668d991d763a346f68b370f5a31fc5fb8b27157e2d244a284fb013612446fc86d7045211bc72c8b310dba008c1588c0d181603a434280c08193366452e82250b8a2a3a060c1710fb60f7204dcd9914ba2dac165404785ea0be438f401d82161d32003c007003a2984373805705fa298a003c0071296298a003ca61000e0b8452b801d048e12cc3eb8a530eaa131c02b8a63142629344dc8ac10e86010431281450db2296c4df83fb0df604dc1918b4f14d2238440f83811106184a020c7430cca198c1008137030100ce31c8046800f298452b80071172294c52f895712aa00ca003ca5f0fae295c53180071192))) (q (q (ReplayFast.packedGroup 6 0x296453083eb006a12fc1f98a550452296c516894b05d614344df86b10be2107c54e883302561bf452d86b10be2107c3e5805714ae12fc3af894b137e28c4235843f0c720a0c04581790646077c04b881f0cd615cc0b4883b057510fe35881dc8257015409543f383ea295a1f5c3ef0465067652f890d03390b46168884887a30ef413b83d0854f010c15343d18f5e25a41c642f980da0ad215dc7a3104107ae65c8a6f03d61c4434a404d809a295211fca5f002608fa149cde11bea0ae45c783db0d360be41e8423b816605e2093cbf719722f941f5868d024e214a118ca5b14be24b441689bf0f6e19041ff8251121615b2112ca5b125a25344a7825b14d21232026c18b009a05fa01aca5b14c6294c01a8a590dce105453086a30a86083414b8a56841b073c45e4035841a05145318a5b14a600d452f823b07e500d601a850d05ca13ba106c03514a6298c52c87d9041a298425f8a5e841b296c529859113a20aec496864f15f2296c496882d14a627442c8864f0a3a17b435180e6833b17cc2b6403594a6296c53180350f66140a01aca6314b6294c2c88a590fb200d45318a5314b6296420a86a305262984175819d14ba035c1f78232806b297c1f9892d006a10fc534419d8dce252c3ec8a5b13a2164415b83bd152229dc3318225033a1944106849b14d22614118450988a62c4a281ca5910d21b9c20a885d10be089428d44f78d46104a258ca5b14be0fcc416892d14220174534449f8c1e008a24bcb91069d123e3b488d10c19102652d8857106615d44d9819504b6202c40e88790c250366049894101b10ca6204852c832b296c49688cb11920c8c2ba8195065111061db899d00e209142f841ff896207fa0caca5b10ae06544d64041895615042978040879b0edc52d86390966091c220806d0bb10c4e6ec8de11c2e0ce20c2c9110309049e093868a85f70bac189838a83472f942e58cb9085a330466b81a28407296c52985910405075e5fb8be5081632e4157845f12560bec0eb8127862a2cd205dc22d0c2500166cd8d83000a36346d18bf719722f9405d812712ea0f32095c2290b820962093ccb917ca10b46608cd71b06296c52e83e516b20f34095812688ff1fc4042405594ba12cc02a8279066108f611e8a5c88e3297453086b105d609dc0ee443794b2125c391875f0fe21cfc0ae41f783ee2222046c08d06c90aee52d885d05750f966cd849f106a02ea17dc40b19720abc22f892b07ca075a169c2fb0b32375c19782f883472d140d142978fb21b9c275400599722fdc1698cc119ae2f9414b8853093e001456680e907990e9e65c868f074d0a5e1698cc117ca335c429849f062a10da0afc3bd02bd068e5fb8be517020a5c0d14291855e0a12126c75f0fde2522071cbf71972360c6c68da3049a05ac30780e316b2303460582910d021cd2010cbf70041038e6c18d8d1b46038a047c22d011e236c18d437b99722f941eb8cc1199a335c23f8a5686d30ef42f8838c81c7038c1b44021824a0082165c70d0595038e5ac80e308e1008665c8be515fa0084095829113920dea23fc49f08fe123a093c7bb024e15fa010ccb915fa008400c856b159a13da247cc7d091e295227bc975077d0f461e8871287b332e41eb8cc118fa29545298c6b0b960f62092ccb917ca172c5a2812489eb0c544e488e689bb0f4c52c44cf90ae04421b6c47b14b605f44f086f310950d8e07a8d831b3229b46f68a5d14b617140608d8d06c6065c6f08e7b1cfa20c44c98df508ae239c1b644b7822221940a1447f99722f941eb8cc1199a335c63e847f14a912963e383f707ea16ca244c6f313c205f43fd43df8a8629821e9c3d309121d1453043d394c6297452a89e10de62c8443188650286295a108cded032e37844c98df506f204ec418843b042209ec4c083951cbe0f4a1d3c5a9074d0a8650882a086bb37b46f08df513020f7c414835d0d3606841a7448f94a631a42f185aa80f336645b58a5d01360ec46eb80790181122652a81f514ad11fe1ec868b10a60a5e09488ba81a72fdc5f287f9052e37d46f0802301a611c223ccd9914ba008c5ac898708e111d6074847087bb2f942e58ccd19722d1452b8d990fda0c54409873515fa04963e6812507b9116e730845a88e7296c41689d10b1103ae5308a6501d6176a165ce85059511be65c873b02e2239407486cb0b79116e73586ff1cde3a1c13f839508ea09f2228c75f10c2233c31f86a0889732e439d8891168a1b2c53f430d9302396472f82d908760ea4186433780462d6453f8123025624d2178c2f1066d0d3e6cc8a5d069e0efa21dce6b0dfd06467358190886f15fc1e6440f8db61fbc4a443eb8d1a214c34583e581d22b321f0c6ff14650f7665c8a7f117611c21eccccd19ae295c42985a30d190f5e20586ec85fb376452f82cf013612441a942ef9cde0e5474382fc85970b2c17743539bda0cbc1a9418594ba24fc0c2432d8daa2d6436e86e91bc20a04445832c86a71b4c1a9432d872a264c196438985020e221b6c13b06d90f56438819286db1b544c086dd1cbe1bfc7378e8706d9064637f848e814f06440538406870b0e1421643d39cde09c4743854886ff361401d837e8797396441243c987f21af21b1cb6b1b1a05bc6d186dd16b21ba40cb83628783052c38243b18a2e0ec40b543b586fa) (ReplayFast.packedGroup 6 0xd4002852b0766091c19f82290551038e37e885f1355018e1fc894b0a0d0016530850d14b6298c4df812b17ca102c65c82af006a360c564854314b233e4746800514ba36641e98857099e20bc63f8e6b070a330422f843514da038c52d800514ba17146cc8be5081632e41488d83025633e425786cf055e29641e98a630a86133c63f838508be10d4536837d198239ac01a882f10ae3a34564850d137e018c52e893f14b629643a3862110ae26fc1fc894b129a253c2ad84f10c0e14c452b8165052e1fc408b897712460e8433a82070cca07e44cd83730fbe0614360825703721e941938613068a17f44ae829480c716ec43e87970aea20cc63585cb0d1a3634060816b14b6296452e87471c2e277467c850d14ae3334047806314ba045c1198dd91bc20aec4c983db1cb204ec37f827b072a09c42a48e850752112c1e040e397ee038c53183f91296141a071c5bb10fa1e5c2ba883318d627742e5868d01c6296c52e85c51b322f942058cb90522360c67c84af0d9e0abc52c83d3070a117c21a8a6d06fa08cc66085cb0d1a030437e8e1714c6295c666808f00c604946ec814b1bc21c1401082bb13260f6c5ae86ff04f60e5413885491cb20ea2031c47b0b3900162868a63000a0fe44a5852b09e1013652a8057072612cc1de853114b601343a8842f04020b0c0368545128e184c11c8062809b295402b84b3009a05fc39b823904360eaa010c7050f4d0016095854314c6296c52b82a714aa296c531812b0a86295c1538a591592143401a8229000a0354010826f100d008635885f100ae0ef452b8a310ebe12cc52d89bf135620cc37c86fd08d6008452d881f0ede08fc3094021864622f4141860904aa18e4019857303be05b40f74005806a08a452d8a630256150c52b82a714b22b2406a800504de201a002c0350452050c52b812b14b2150c5648a5b14c626fc55689ab106631ac37c82491c2e33340958cf9000a295c63f8035105e366c6c180211bc62f942058cb9052212bc0eb843509460e146608cd7024e363425e851901c6015c1c985431d1a376472c82bb0466264c1ed882f199a32e45f285cb168a366c0e18a62854f29643798563166e072c58840d594b626fc42b887d0aea220c37c8613045a207c17f8323050618e412c83ab14a20e8c15340618646252410088d90d2e018406a418394b21f6437381830b35092637e86f914b626fc416847b07d2184c405823f84920af20a1ca57025629642a18a6314b608fc37985a50396050a11fca57025629643f886210a86296c53189bf047e26cc4d586fd06020624441879713ba19bc3098677103e209c4bb854d058a1992180c12b14b6296453189bf0a8608fc4d586fd1066385c01a86f914ae08a456483011bb220b423d83e90c26202c12482bc86032f942058cb90522360c0958cf9095e0abc52b8a590c420a5c635842d08be10d42518cc1006a20bc63f85cb0d1a363425e8519199a335c5a283e502d608cc6cd85431d1a298c6f0805707260aec4c983db03863962162c91114561b7a15ec4b300ae27ec1c982bd0c722c9416242f9847618e215dc32f1115070e52b8d8314b6070c21d827b072a09c42a48e85075239ec73e88310e0a262c22a8b99172508fe52d826f10ae201a119c32f0da9070e735813a82d3297c496882d047e284424d86350c9205a433141799246295a0b4ca5f0df60c8c1f48b428257296c53189bf14c229646c18be5081632e414882af14ae33340b48a5f1bae24b40958a5d1b32171442b8473108231ac495842d0d8e33043678cd70922070c52e817905ea1e2c52d8a5f105a24b415a88a3114a215c4df88410976375c67c885304621d147468e591cd6385c1b1423194be0a8c11f875f142218d44428961093105e652f8a5b137e20b459e8857125a11ec279825b158e21242f3819d06062314406412b94c600d452c8a6114ae05a40bc8a5b14be24b441689bf0256165417a87450f1621f2095ca63006a29645308a5702d205e411886b1046604aa118ca63006a29645308a5702d205e415d8a5914ae298c01a8a6102d205e452f847b044a08c452b8a5914aa296c42e885f12ee2cda118c2f504610aee2e082f509da0f9c1fb8962846708a452f8a5b137e11ec11281d910b608c40218301080218e44668a5083b3297c23d85f100ae0ef452d892d105a09bc53480a114f22b1c0998a510bce010c0ec423194b6297c41689bf09de158410782310189076643d838282f3297c3af894b14222214298878f05ea0ecc123833d14b624b441685c103ea295411484b30e8218e417c416994b605a452e85c51b06295c5f2840b19720abc5318a61097e252c52c83eb10ae1e0c2dd831108be0a44363803507a620bc6608c7f18d6172c34781d91b320e9c536837d10fa27744df89590df220cc7358797145a3a343af82a305d614346668cf910e603041d8808f1bda21d40b7852b04660cbc1db830b0e6e1cb4074858f11c2080408e842b067e177404b8bf7098a0ac412b814b0c2620b44138dd917220a4a047c6fd0ebe296c151894b137e1bd444a846b117a0c8c50289610c12196c0f8845d14e2154c15a89370c7a023c48a864482d30fac52c8a61097e298c4a582eb14b626fc01a83f314aa08a40b4885712b221f44418613045a207c17f8323050618e40ee416994c6)) (q (ReplayFast.packedGroup 6 0x297c1a582d5017627120f7c3db16ba0bc20efcbf708c611d20e1c2d90d361c24165418585ce0f1a0b3cacf0659058e20383fc829314ac04a8348809b296c53189bf144e0132062c23516b1013652d892d105a257c28f8aff018a184c2c38251029100165308a5b000a0614026816714c501360b1800514b229540e18185009a297452d800714c6075e37a879c8387001c312817314ad05f637a817d0d6a11ac5628304830b298c52c804d14ba296c0b1848102c6001452c81c3009a296c52b8a55000e06e452f82eb030a29542558a5d0162298c0e5ca55000e1f5c50986f5005a234434f8323028a22f41d782ad023a07a44cb41c3809a297452d885714aa058c52c8005000e295c53181999426066454e41b990a211ec269418589fa1484187416394c200140b184c714ad027652b87ad17ee1d2c52d854314aa05ac52e885719f214ec29f87d714c60274563894d0ab622f42b78b6f0bd619e401c87f3133619f41f18a1d144611720b5c7d70c4e1bf408580390891058e0028a5b14b205ac2a18a63009a058c20c8cf90a7614fc52b87ad17ee02741fc85068303253c419409d94b6298c20c8a5d0b8a36646c18be50816295463f838508c20a1425786cf013a10d4536837d14ae05b46ec80f504663334184882f1cd63964746872b18d6172c70b8b490dba25140608de10576264c09d843b04f60e5413885491d0a0ea473d8e7d089a1c142298b130fc505b642880c282d7296c0b1800514c612fc20c416394b200140038a55098e295a0accded065e20e20a4c82d144e1a94356862904bd01365318a57009a00140ac816302d6052408f416b800a05640b18a5702d600140038a5882d7295450a8504823f296c4168a27125a17dc4df811f044a103410786a507fe29a4474895f0b0e0fa20b1c145100505660028a57009a03a652d882d144e24b42fb8a59098e1f5c07488510e9623f41848a55133e0ffc02b88e9011a1bec1f4404d809a298208fca5b0b1a058c32a404d809a297c0028159023e131c52b411f94ae150c52a8a590a72001c3eb84eb023e298a0b3c44314a505660268a5f0a860f42026c04d14b1050e529803f138e213a095cb8f00610136002812b000a013452a84c714ad04ae0038a55098e295a074c00714aa1bcc0748a56809b00140268a5b02560014026811f14c504ae53187550612015c046411f8dfa1bec235894b1426241452b40e98fae1114377820c811b26fc3eb86630c02189c31280e10ab629a42ef86230dee1c9c30e404d94c6001452b874b14be143452d8a6105d60c244df811f14aa015c0748857097e08a425980d50a7e14ec1fc894d129e13c40d48b6f0ade1be41918201050618242028639011a0132074c00514ae047c52a8a5b000a0c245308a5f01d1047e3a58b3681d308a440382a905f100d637381cb030500c64c08b5d0dfe09ec1ca82710a920ea472c400594c2295c0028dd70062366452d8a5d0b8a360c5f2840b19720a441578a5f14c611cc635842d08be1b1c3678491198200d426e882f125a200445288a3137e20b425d8b3d10ae094c095854314b233e474684cf086a31fc73580f514da172c3468d8d0182030c0b7819701d208c472c83c31c2e0842074c19714be375c4a58e590786385c10840c390ae13cc23d832301c100c652c8a6114ae04ac2a18ac90062296c0028a5f125a298c41689bf006a01cc03182a714aa02fe2e08807045218e2039c3b314b624b411282830eba14ac1238b37067a29543a0800f0966059a030c27b1cb204ec1b7403194b2296c0028a5f14c604ac01a8a61004a2b242a1806114b604ac5318a610a86001401280bf000a04ac52d8a6114c600d4012854300e626fc52f882d125a018c5648229006102fe52a82a714ad01860308a55054e295a030ca5b045201841538a5680c3296c53089bf105a24b403186b10be212cc07183bd00ae295c23d80bf04de2174214816d12ee018205fca5714b626fc416892d00c629844d58833049101ce1538a5680c7296c2ca887c8063296c4df8a5901c6298452b847b1376047c42e82490395009652f822508f6295a002ca6114c6001403182e5065e37b452d89bf02562f942058cb905220abc01a8d830a86296467c8e8d095e00945fb83b700e604ac2a18a6300c6296c05f812b0a8614ec29f8a63000a018c01a8a5b14ae0a9c0748057076e0b9452d89bf10ae21f42ba800f096a220c37c852b048e245c2e0861307260d0c19f8639045a029c0188b5b01862632074c005006a0edc114852b048e0aa419f40bf94aa0a9c52b407394ba36641e985c510ae133c2dd887d0f2e15d441786cf18fe39ac6358311096a277437c852b10de0d4452b85cb1982117c0b28737074e1a340748a6d1b1a03041da860f199a065c0b7814b0b32378c5c68df507b60b4c5ae83e11c2e1c22012ca5b0256298c4df800500c6150c52c853b0a7e00d4012812b0a86298c0318a5b028629541538a56804b29741e984cf0b7621f42ba84b50df214ac11482e510de0edc1a8872d0e6e01242c781fd017e03344f1834104761ed407d802500e605620b2ca5b19c633942e688410f52196a0a1c12b0a86298c0318a5b02860a9c52b4143800a0b94295886d07661d8c095853f0a7600d41aa84b30a86298c0318a5b0286091c43689bf0aea1be42ee81808287) (ReplayFast.packedGroup 6 0x234404c401d8eaa294c01f876d14d200e400e4035800a299401a81f514ad00d652d8079000a2994531894b14b226fc0718be5081632e414882af1d1a360c52a8c7f070a330422f86c7006a29746cc85c510fa256439588570f36277436786fb14a631ac41785cb074e1a3c536837d14ae05943a781891bb22b3c52f8ded1c2e0cbc36987f9016a170c0608cf910a5062652d89bf14ca065445f40b593260f6c05a40c59bb208fa01aca5514c2296c03c8a63137e0014532894b14b2295c3af805703ba06f41978ded1b062f942058cb905220abc52a8c7f070a117c3638cf9086a128c6608a6300f2296452b8a611242015c0e1882f14b60014532875f006a31ac2e588731b1a12f428c86d30d1e0ecc70b89bf12963a34516835107f6333437c8b450726056c6ec803b0ff2264c1ed81ef03122fdc0628e5883df385c1f285c30169077652f892d142220b4087805d06460fea05ace59016906263f8862114b626fc532894b1d1a360c43e8189111a1e6c4ee88971cd605942ff8a7f11ca0b7c0f741c394c2296c03c89bf000a29944a58a5914a61b9c1fd41bd800a299452c8a5714aa298452d807914c6252c38c863f064603b404488068317294c3518414806b29544df894b099200d2062ce6b1b06296c1a980c508de16c20c1c94b15d903166f68a5f065e1fe4369899307b639ac1a980b51cf639f441880c50b8501e65318a59000a299452d8a5700f2297c4968a11105a01740c18a5d030b296c4968a65016e1d7c4a58801021e159c25c83230fd202120c1c00514ae29940fa8a55095a298413b807914be296c496882d048e1cbc03682b4819f01b43094079800a299452c807914b6033c52e8183000e120452a4183800a299452c8a570ebe060c3f78a088307060c52980cf14b20f4c2558a61026a01e452b8005003e056c70b8d83019e36645f2840b030631ac21684611972117c6608a5314b20f4c4178c7f0b960e9c536807919f221cc6c680c1032e264c6f6832f14b629742e282850d8e1b3c1be86d314c20edc17083511cb21b740f48135008212ac05e80051cd633e43748a53105e385c43980c10b862d74742827f072a09f42c28e811cde397c72c415b94ca28443af894b117e0e9408788cb01220d0a090ca5d14b619c44208e5914fe397c0a581c2817b39ec22681710b1e062c0fe88e1017a108c210815a819f00145328a5914ae1d7c06787ef1411046e47281210895033e0c18079048e12a4530827714b62954397806d017624b440040bb94a629841db82e10952295409a804104ee015c25381e914b6091c036872f003e26fc42b80bb0c2608b410780cf023607741d5846507462c2c2ec84070086061407940cf94aa04d412384a90bde265c292815a816f282c4e7861a816b397c16c843b050239ac177407994b200141278a6119f22f94205818318d610b42308a53000a296452b825514aa20bc63f85cb16922a3421a8d8314ca21844628dd910e600ec14284af0946124452f813511f600ac518875f1c2e12ac3978ccd016e29840c18a5300f22af40028a5914ae095452a872f0956296c123806d00ae02d205bc0c11bc202dc0a58e6b047d02de65c8a5314aa20bc6358be518fe172c5a28a7f024a338c6728bf70fe2045c3a881bd0316238205aca6510c2233c31f875f14b6252c4df88570646162c30989b5010a25c44c1861d11e901e652b800504ae001452c818314a6295c05a8a5d019e297c1278be50816060c635842d08c231fc2e58a5314aa20bc5a48a8d074e001452c8a57016a33e4439807914ca1d7c70b832f199a252c3c7826f04a239ac05b8e58819f296c416824d04bd02d65328a310ebe298452d82770546248412b80cf152229544b080b4847f1c1411f426f94ca11fc31f87190645097e532847b0541095e0fa8a6484ab114453240cf94b6299452f892d118a033c4168a1100ba26fc38f83170ece23bc5348893094109465328a3100560c92126c9bf167909265298a55105e2f94635842d18fe172c5a48cf910e502d6532875f14c209dc1de838d016a02cc4ad89a30f12162c5128369140a29dc358820f0012215c22e8222830729640c186db000a29941268a568307298452a872f000a299452c818308e6297c52b8a6104920edc170835101a311cc52f8a5b13a21f642c882a31296215c46f82f3087a277406889d90eea1fa45388a05074907b602b84ad05c2189431386f100be096c37281ec849329642398a5f14c200145328a5b14ae1d7c11dc2e1083a08c402f86f084731d7c20e412794aa1f64532863f046a1b9445e86b70a6902de6ec8be508160e1423082851b0612bc6cc8a5b14ba1714367849114be08cc36e8bf7000a32e46608cd7024e03046f08313057639ec73e88311326262c22a830d0afe2e4405b87048307001452c818314ba08ec52b418394b629640028a57030608e211fce5903f1060e52a84ad00ae29943af894b0e32060a11dca6514621d7c52d89d10fb21644151894b10ae237c004843d0c2203444ec87e913a507b64a481ed0a69060e4a58182847329943af894b0e3208c211aca650ebe18fc48142318fb21b9c27b841483af0ddc0eb420f85d209d2106c3b90635081e0a2843283f308cc15d86dd132604ec37f83a90711033e52f8a110ba502ee06780ba83df264c2e181ee8177)))) (q (q (q (ReplayFast.packedGroup 6 0x3042e18b5d08b6010c0a58a7f19c6339418a86cb108206cc0d781b1036a2a2c56f83fd009e076a047c06d14c229643a28a6314b6120452f80250176298a036ca61004a0edc52f82e114b21d140028a630ec2023c03683d30122295a047ca5914c21d140028a630ec2023a036ca6114ae103c52a8239026a07b2020c14b0085004652c806d07a6009452b8a61076e296c2e28be5081632e41488d8319f212bc6cc86cf0e8a385c1578a63000a1d84240892118fe0e14660845f086a29b41be808f105e024463585cb10e63634060816f032e264c1ed804103561e441f7852b09860e2c0548011042a091405780f7013e032c1a3404194c2295c490874514b612043b08097003e04d44178a5b10ae26fc7358a5714c201041db84ab1c2e37b452f8dd90b860cbc1a881e916ba02f4666845b168a010c090814b08d229fc67183150d9621040d981af036206d42018adf009e058a04bc18511961c7a048ca5b090215dc14b80d1028a0362047ca5b14a6062c11d84b080db0094530874514b62964531848114aa00143b0827702a2295c4908a91083a12a4123806d100202ec52f4079905e16aa021cded044100960128b39000900e652d8a5303161792016ca53031601fa012ca55000a00e40128a5d035629840d68639100d009652d8a63005a26fc7468be5081632e41488d8319f212bc52a8c7f070a001401c82af08be24bc2518ccd14ae2a9c70b8a6114b21d8442b8e6b004a0bac03c818100fe294c6358321105e172c6c68b45097a14640478a6114b6215c4df81ad035618e40418b55119a17c452880430799023e06083b10466023c52d89bf105a2cf4061408f9bb2378415d899307b60cbc01887050296049453f8bf7062a1b2c4208117028d020e2598a5b05fe090c11680ce80ff1b9c03f402594b6215c4df8a5f004a11ec2798323135500be53087c7076e00bc1c7407f839e166a03cca5b10ae26fc4a5800901da06043cd808e80bf29843e383f5098500de53082eb14b6215c31c84b3010500b652a8005007200dc52d8a5d14c2150c3c88a5914c601fc002803914c2150c52a803714ba1e440d681ab14c6296c4df88571cd600b46ec885b05f6010c49c80f2805b29843a28005007229842a18791108e00dc52e8a59000a00e452b800914c6296c05b8a55035606b453085430ec20bac3c8838b00be294c72c8e1719f2333465c8be5081631fc1c28cc119ae215c4df83a31082214c060882f18d6172c5a28a7f0296378c0108e5f1cde1c146c182af08be24bc6cc8a6d07620aec4c982d907520a4425784a30b8a0df411986dd0876258403c88311d02206c015802d140a07c422e8043056a03cc116893880f3296401b8a5d14c6296c37a8a55000a00e40d58a610a861d8452b8aa707de0bac43587910716017c5298e591c2e360c5f2840b18fe0e1465c82af08be24bc6cc8a6d052233e425784a30b8a0df46668cc119ae215c4df83a31082214c06083b104661b744178c6b0b962d1453f814b1bc60aec4c980211cbe0b6403c8bf7003e04d412984ab0f8a11642e4828f0b5e1c240c884c305c600ac39b83bb012101fe52f892d105a11cc52980a9137e07542798b3d02d21d1203cca55026a297452d885714c20bac2a1838b0746094c1ce8397095602c41f78a570fe2182c48887510f8a23844cb828f0a4202ac396405f8746296c42b82eb14aa12ac1f78543000a1e440d681ab14c61d843ec86e70f56017c1168079026a02a40a9814f01e629444708647023a10bc1ba8535082501e652d8857137e080c0c588bc806f298401c8543000a1e4452a8a57035629645318a5b00f201fc5298135137e00dc5318a610072150c00281ab14aa01e4238403794be015c35880a103b217c401b407f94c2150c03f8a5f08e101e62568a610a861e440d681ab14b601e452980a9012e297c49681d51002010c036824301e5025e52d8857095a29842a182eb01070ef41b48a7705fe090c036822280f329842a187910356296c2c8847314be0bac1de836914ee0d6417f403994ca295c0fa807914ba299452c8a630072035c63580828073296403c83d3007204d452d8a5d14ca298c37a8a570956049c635808394ca295c5318a5910c223146ec807919720f4c5f2840b18fe0e146608cf9007220bc2e5887301823784157845f086a03d452f802b0c7e296c52e85c51b320a446c184af0d9e29b41be86f5016e385c0028761129626fc0048857030609bc2c58e6b13b22fdc50280c502ca2d9459581a68073296c03c8a5d14b2299453186f5000a1d8401c407994ca295c0fa8a5514ae29945308a5914c6296c430863f119e015c0418a5500f21cbc5304083929626fc19183fa80f329542598a5714b2298c002876100f2015c31f8a6514b61bd44a589bf10ae0c8c0c1858b12922264441861d0216184c4b887fe80f3299452d86f5007308c4529403592de05c409188a11249001601a8a590072001c52a800514ca07d452b4039800a296401a824f14c5007652a8a650eaa1f5c1de80570132299452a8079003a28c43aa87d70b16123c38c83230732039411785df012e12d434b811d0cf619b43b5803902161dcc06e8082813322e44ab895502e6096c191810b00721f3a03cca650b26130437d86fd01b500763aa87d714a600fc37389c7088e039445e801d0eda) (ReplayFast.packedGroup 6 0x215c53181990f8e298201fca6308f608940264039801e297452d8857006e0fbc52c8a5714b6003c52e8029007e00e43f7801105ca00143b08a6302fa010452b87ef0d72296c01f89bf06da010c57440418f2a180c1f6403f8a86298201cca5b002229645318309006e003c52e801114b200e40028029007e00dc0088a59000a003c0148039008100fe5308a5b05ca05141d786270c4a29543eb8a630282215c2ad804d14aa12ac05883ef0f220d9c01f83330a420112021ca6114b60b94201884905a2184c1d1822d103e22f4143871d0a1a0192020ca5514ba296c3eb8a630282215c1728a570ec2298457488ab009a080401fca550956163c05883ef038206ec0db81bf035606b43c8836703d20ccc2908483029a086c39b83651162219c1cb831c807329542558a5b001e29740148a5914c2001401b84e909b60b9452b80110ec2298c0eb86f5142600e43128627117a1c6c35280b10c5a1a9452a84ab139a072c08e8453087100e6008800f14ba296452b8a5b0052298c3eb86f502e61a7a01bc011005229641278a62805300140088a59000e29544538a56803b295463f8078801f003c0088029003a295c530854301d2298a00eca5714b6296400e8a610022298c20c800f10a211ec2ad811f077a081c0264029801e0074532801114b629640dc8a56803b004452c800714aa1f5c00287610de62354300400f800a003c3b08b3714ad003e52c8a5b0022007452d8a590072004452a800500ae1d840078137011a298a00ec30914c5003e0078a55006e001452c8a5b007200440038a6114ae019c1de8057003a14ec29f84d509be297c17584b30b2e241c0348a5500ae151447f84b30b7e029c12383490586024c05c8028801f29540088037000a296401c8a5700ae12cc52d800714c200743b087d7040204e42b7885d0e2e18941de84d509be297c175816b060e003c123811d0aa21e4c53189bf0ab6207c06a81d10c2500de01b80050ec22cdc52b4037807200dc52d801114b2294c373803f14c2297c02082eb077a010c0a2862513aa22f407382270285010e01b800514a61d8420e40378022295c0338a6114be0104002803704022ba40f9827904e62d5201bca550966015c530869700f601a41b48015006e1ac2020ca5514b6296401c8011000e298400e8a56807300e423e8a5f008214e452980050ec21072020c01114b21f5c01c8a5f000a1d8453085430a721994100804114aa010c02b807b05ed010e52a800514c2150c1de8277071a01ac5308543006e11c2020c01114b21f5c379844e807737b419787f88073298c01c8a5514ca07d452b403980222964127800680672d7437f8041004b09ec2a4838080232964530802514c600140198a5d002200e401d8a65017e2ce452a403b94ba091c3b0894b1422011c5268ac114ae07d452a8055100e015c1598334802300cc52e8a61000a00ec0198a5d14be00946668a5714c20ecc1708351065e37646cd8a5b14c600447468be5081632e41488d8319f212bc52c8e171bda0abc0028761145a252c0fa802d14aa31fc40380bf105e015c1c28089056e330422f86f918d6335c21a87dd0b96128c536856b168a124456783e50da61fe42e180b4807729940d581ad0c72201c59c8a548067296c5318011137e3a345f2840b19720a446c18cf9095e296470b8a61004a0abc00287610b8a215c7358033125a11cc01c8c6b085a117c21a84a30076296c416892d137e018c1fc894b0f8e2994271807314ad00ee6cc83d314da20bc52b837d1082133c1908c7f199a3634060816f0b962d140cb8a7f1326052c1ed823716ba1bfc01d827b072a09c42a480419d0e0f2a01dca5b125a20044df882d167a02dc4a5819514221024501862512c212e2019ca5914c6004452d8e6b10ae17144df8e8d17ca102c65c82911b0633e42578e1714c200946f682af000a1d8452f8dd905c20cbc2678a5518fe00cc1c28d9908be1b3c21a849101ea1b4c3fc899307b60edc1a8804114b6298c0128a590022297c2678a5514ae0cbc6f680331bb233e45f2840b19720abc63f838508be10d407a87f90b8a0a446c184af1b321b3c24886d31c2e264c1ed8cc11cd6215c4df8e8d000a1d844a580d7153200b43cd8c6b13ba20bc0b285cb10e603042e18ccd16ba2d1437f803b14650106666818100fe31ac19085cb0182170c5ae86ff146609ec0218395029609c408d8886805f00bc1c5403b94fe0102019ca5f004a29841d982e106a2004452d885714c626fc52c800514aa12cc027803314aa296c0028a63004a29640088a5f14ae013c417832f1bda37645f2840b19720a446c18cf9095e0abc63f838508be10d425184910da633346608cd710ae26fc7468e1714c2252c06b8a9901c606043cd8c6b13ba220c0b285cb0c26214c5a2822d103e363401d8a7f04b61fe416f82830b8602d40d584e705fe27a2019ca65035606b443a8639010617c446680330e6d013e3b0802c802329843a280110e5e29540fa8a568023298452c80110e8a00142738a630ec2013c04b8a56809f009452f832f1bda33e45f2840b19720abc735806d18d610b422f84351bb2023c07a87f90522360c25784a309221b4c70b899307b6294c52c83d3026a295c4178cc114c20b840088745000a139c5318a5b137e120442b846518fe172c6668873168a)) (q (ReplayFast.packedGroup 6 0x298c2798a2706462d4c5b7400b8f8e0fdc02f400994c2298c52c800b14ca002452f8a11118a106c52b400980162964531800914ae11445324009800a295445b8a57199a0044746802d14c6299452c80d714a631ac0048d9917ca102c65c82af14aa31fc1c2845f1982172c41783a7003603b46c28a6d05220f3c167875f00161e3c6ec849112b2252c2c58e5912ce39f400f8e170d1e0014735801d0056068c5c08117167d00ae6c6809b1b460e446f08cf9066d007e0168a6314ca29643af800b0f1e376470b8c7f17ca172c52a882f1972102c1c28cc1129639ac0028019159e33e4137839110e6077c07f401b94c6296400586fb0dfa1d3c52b400997ca102c0168cb9055e295463f838508be0a446608a6314ca296400880d718d6172c529882f074e0f3c4a58e8d000a0e6c0058e6b05da098c1de8a57199a28c43af88610c7e1e3c38c8009144a162c4a88e171bb20c8c2368a0b19f202b44b080ed12b221cc5fb8d85136e259c27d81251b1a16c40518e591cfa124425e8166802300440178a568023006c01684dd17ca102c63f838519720abc67c813d08be10d4167803b17ee3664002839b14c629640058e6b14ca295c6668861118a00ac70b8dd9092200440058a6514b2298c52b8861000a09ac1cd89d7119e1b8c11a401194a631ac2458249105e007c0378125042e008c6f089a71cb200dc4ba8010807729643108a630016299452b875f10c218fc3f888cf06460eb200dc01b14ae00be5318a5900161144532401b94ca296400d875f14ad006e002826b14c629640058a65005e006c52b402f94a60ef452b88610c7e233c26b89508037298c532800b000a09ac52a894b0b1628442b081e90952006c1cd8a59146218fc38c8a250336057c1d5821f09ae04c40968036805b002c52c824f14c500a673d8e7d0e7620c44c584551722032200dc21d041d00466ec8a5f03f20ce43828e7b002239f2007c7ef04561372005c00b14ca07d452b400b8036295452c800714c6299452b875f021e001445b8be5081631fc1c284611972117c660894b117e159c70b88cb145e28a41918cf90052252409e843517ee1dfc3bc8ccd19ca335c42984fb0ee2294c635882f024a363c25e8519001e2f942058a5518fe0e142308a59000e32e422f8a650036295c53188bf1422252c1d2875f021e232c1918cf9086a33042b38949199a335c3bc8ce510a600a45fb877f0ee231ac529882f024a363c25e813d09f6146470b800514c224846f68e6b095604d4245801f02b62b840058dd70da6366404d80230ff237844c98df507b626045ae845b0e121a6c3f6834f1b0a1724407400f9d1a03b44ac8d85136e26f4013816f16ca065c1df800e8037006c530402797ee32e40028be5024a16c401e401b9cb2297c5f2840b14aa31fc1c2846114b2001c65c845f000a299453182e1076e0d441cd89a719f210d46ec8cc1034222dc52b802f18d6172c346875f14a600e401b8e8d065e37b409e84fb09221b4c0168bf71cd600ec00d8e17004d00ee52f832f1bda37645f2840b14aa31fc1c2846114b2001c65c845f000a299453182e1076e0d441cd89a719f210d409e8cc1034222dc52b802f18d6172c34684fb09221b4c3af8a530072026c01d83c31b3200dc746802d17ee39ac0b886e905020e5413e85491d0a04ec0ac8de100463334092403994aa1cb41db8005048e12cc02b8263027e04641c9817b04020c7a01bca5314aa007c245825c805f0a5c37880d6805b29645328a6114aa295c3f8862114be1d7c00283b707360b841a889a70e7a252452981370e5a10dc084825d00921d642a2849d092603340c3402994ca1d7c0e4847f021e0c8a013cdd914be298c6f6800517ca366404d82fd007620c405a85c9093e170a010cded1bc20d746fa84f5130100464c58496801f08dc05a400b8956091c1328057078a24f4161400594b600a400880050832298a002c00514ae00dc52c80110016229c010800f00522984273809c8043298c008800514ae00dc52c800b114e295452d800f14ba17146cc80270d9e360c5f2840b0ba231fc1c2820b14da0df401480391c2e019c5fb84cd09ce215c74682e5199a1d8401689bf02da20bc73581811bb201fc07a8c6b064208cc0608de10576264c1ed80330042052c0178c0d18161a04021400b8022003c52e8a590072002c53186f314b61f5c2448625089d002e0088a5b14b2002c1848a62805f33e4158400b94aa296c0078a5d0b8a360c0088a570ba22f942058ccd001631fc1c28461102a1b1c00280370416128c6cc8a6d06fa00e442b8e8d005229643eb876114c639644df8e6b033200fc6ec80f5046601041fa802f0f2620c43568e170dba1ba40128e850276264c15d8de101820c845aa85910dce04cc0288715031e08144d08544805f296c5318a590072003c52e8a5500820fe443e84b5006e0fd400284d109b201f40088a570052215c01f819914c20b940588043051e01140db81ad16aa080446680510b1e1cdc2a2832b069a105c212802e808b0014008800f14ba29640148a57006e00e45318a5b10ae295402083f910fa12d41fa84d109b200fc1728761051e1e540df81ad16aa15444668051023a05fc39687430419010e52d89bf10ae100c4248613074608b40df83188083296c0078a5d0022295c52c80290072) (ReplayFast.packedGroup 6 0x375c5f2840b18d610b42308cb908be33e421a813d198220bc3a2801318fe172c43984fb0922026c15286dd1b322dac74683b7132a14ac73580270ec22d544a487fd048a1fc4218887f0006077c6c780230421009e0048995000213fc00c4025854a1b747358df506f20ae473e88311326115c4738981006500360ff8a53157e0e7c114852b0be209645aa8087001a2b041ad8025082210ac21388e0804b074c0e6815c803f0edc29585c10966087c123876304c61cc4218813e803b1fe4374801b9326018200cc001000a002452f8a57000e002c0078a531cb200446f68dd717ca102c635842d08c232e422f8cf9086a04f4660882f14c61d140098c7f0b9621cc27d849101360a9436e8d991d1a07fc1cf8e6b164227744ec8019000a39646f68dd717ca102c21684611972117c21a813d198220bc63f85cb10e613ec248809b054a1b746cc87451d1a298c52b8a5f1cd618843138bf701a603844c98d85199a00cc6c683dd003a368c19b8236803313ac3e987df0ad21fe44c980330276260437f8df500c2378422681770046041c66681ea80271bcc0888863003d003e5318a55166e1d741ef800e8017000400480050016004c530400b800a002400084dd00162982009ca5304521f1c1fa85b28017098c0054001802237b40038a63001214ac6358a5314ae375c52f8e6b000a004c4a58a110ebe298444282f5076e00643d981f514aa08a44178abf00020a0c31283288003006c37d832300b200044b68259012a1e6200dc47f0036110410f803880372f94205842d08c232e422f8cf9086a04f466081f518fe172c43984fb0922026c1528d991d1a298c508875f129622145148a2f000a021423f895901da1fa43bc8bf7137a26dc6c28ccd19ca0cec5b285691b1a1fb401382928033295c5318a61001200445298005135207d452a822914ae07d452a83b700120bd452f8a111296004c29580050b6600041fa87fd048a09a43238071071608b414c82ab033e017410981fb0d3d00460038a6314a6295c52f8009000a13cc0088a61076e0e7c2a1853f14b211ec00d8323001e385c00f8229105e2afc63f8e5900320fe426f83f5099615d41f889bf1b0a00942598057043e091c13182c30e5a04fc0f381190212078c0e2812e804b2f94635842d1972330467c85cb10e636347468a5914c6295c6eb80051b3200ac6d18de116b211e46d887f717ee0634310893f0fe217fa00cca530012295c0038a630022297c530854314b211ec007822909e60c8c00f801b0a7e00141cf83b705ea14ac0168387028a17c410c854b048a0064259805701020b0c09f82c9058e079c049834906be01dc1ab89f91509006652b800714c600240088a5f14c2150c52c847b001e14ac529822909e6006c191801f005a17c43fe8dd717ca102c635842d08c232e422f8cf9086a04f4660882f18fe172c43984fb0922001472c8e171d1a14fc1cf85cf1cd6366404d86d50dba00643628ccd17ee04940118de11116264c018813b0e0a1bfc0128e851cfa113428480288033366452f800900222984529800514ae001c531854314b211ec0078abf045213cc00d8323003e00b40598157045a14ac2f887fd028a152c5f28c6b085a32e4660882f19f231fc2e588730a7e0e7c6eb84f10352158400c802f1bc22d646d18d8d1b0a215c496829d01c20a7c0ce8371021a0f52017ca5f001200445308a57000e298c52c801b000a294c2a1847b001e396470b85cf1bae2f942058c6b085a118465c845f19f210d409e8cc1105e13cc191801f18fe172c43984fb0922026c36a86dd1d1a14fc1cf8e6b111600ac4c98d850276215c49680e10dfe0674086889100c100661168a531b5e0b7400c8123051a0a2c4fc8ab103260552015ca5f0b9e375c5f2840b18d610b42308cb908be33e421a813d1982172c43984fb0922026c36a86dd14c639ac445802b13260064091813b12de1bfc030402d94a6001455f80090452150c746853f076e0bd401684b300ae087c1238263010222cc161813f05122c343a483f0805b375c5f2840b18d610b42308cb908be33e421a813d1982294c4178c7f0b9621cc27d8491000a2afc72c80090452385c52c8a5f0b9e298c52b8e6b1b32026c36a86dd005e1d840d68949199a055c44f87f116da2fdc14d8289024a36146d7802315fa3784016402f9b322f94635842d19723304529882f19f231fc2e58873000a2afc72c80090452385c1cf8a630a56375c27881a9005e297c2e78dd717ca102c216846108be33e421a813d09f6124404d86d50dba366463f882f001208a47358005001a071c6668ce3003a29fc0118de11116264c018813b0e0a1bfc0308e7b1cfa1134418845716260b6c0648afd17ee361430f8178805f055c44f8b6d05360a246c28daf1b1a368c5a0802a805b1c14445812a8057297c2e78dd717ca102c635842d08c232e422f8cf9086a04f466085cb10e613ec248809b0daa1b746cc8a6314ae39ac4458993006204ec38286ff15fa00ac030401194b2298c52b8a5f0012001400d802c800f295c0038a5f0bee295c52c874b0fae11ec008400794b2001c2638a54805b1294530402b99f229645318c6b17ca39ec73e844d1062262c2298b130c1e2fdc31087f10a9a05e42d3866e803f12dc52c400f94aa003c088401b8026252c50889048023))) (q (q (ReplayFast.packedGroup 5 0x2b3c36a86dd199a002c3178de11116264c09d80310dfe1c140078060802b00140008a5d04c6142c45b8a5514ae298c52c86f3048e00242958a5f164212d44ef89db1306016c2188a3f05ae08f4166864b0c8619242c1828f0c8a15b455886df1056119c3334011921200345908a691b0a29b456786d50dba0044077822d0a8e2434487873906921a34049862f02e20052008ca5d066200442ae40159bc21ba4445801a802304740ba400d94ba098c12384b51306155c51f81f70019003e0b08034801b297413182f50a16091c45b852b066215742188a3f023a08f40f388890d0e024c06f8b25034a0d241048075018e079445981030512099a003cdd70002366c0028a5d05da2f9445b83d70816118467c8a5514ae00242638cb9027a1b3c248845f086a296459b875d0eb6298c37981f5048e14ac7358ded0b822984285854305ea098c746878d02e23964005800714d2385c1bf4007964212d400385570e61002e67c8a5517ca0f641bd848517ed001e45b8a5514ba091c1e284b500b6001c2188ab710fe012c15f400788620b02001ca530fb215c4355824a80032964531800314c2002452b875f0002001406b854313521072001c00114ae29843a282970c4e18940788a62800329645308e1717ca31ac216800719723304529800914be295c005800f105e33e453180010e8a004c63f85cb10e6375c205846108be10d40028011132a2afc00f809b1b3204f427d84911cb23a341db82291bda14ac00186f9001a00541fa87fd048a09a43bd88af199a01c439680251bc2008c09280a517ed000e00080050012297c52b80070016003c5298abf1cb200446f68dd717ca102c635842d08c232e422f8cf9086a04f4660882f14c61d140098c7f0b9621cc27d8491132a007c04d82a50dba36645b58e8d1cd6000c08981150eba18ac5fb80d3199a04944c98d8f004600cc10881290041000e6eb8be5081631ac2168461000e32e422f8cf9086a04f46608a530012297c52b800b001e20bc53180010e8a004c63f85cb10e613ec2488e59002237b4735809b054a1b74001886317ca102c216846108be33e421a809b1b32004c63f8e8d000a215c58c88651b0a25dc5b489231b1a25244de89b717ee034c6d187e90fe6264c23c8569107a00ca001c001000a002452f8a57000e002c0078a531cb200446f68dd717ca102c635842d08c232e422f8cf9086a04f4660882f14c61d140098c7f0b9621cc27d849101360a9436e8e8d03fe0e7c7358b2113ba276400183f90aea00644de80fb01fa04141b089310039000e0048a5f14ae001c005800f14c625e4000800514a62afc72c80111bda) (ReplayFast.packedGroup 4 0xfd41fb85b2800300040018005116e295452b81f50f8e2982001c00914c2150c746800714b2295c0008005116e29540048b370eb6131c53186f303ea33e459c8a5d078a297c28582f504c6000c1fc83f507ee132c15385f106d6385c005829713820f241fd848700a61cc412085010291002e0008005116e00242958a5d1bae297c529800b01260d244bd8a970ac9002e5f28e590b9e366c0028a5d05da0f5c2058461197204f4367849108be10d46c28a6d159e1b5436e8e6b02e21ba40308993111637841ec862e800700140008a5d04c6002429f853b000e296452b88b714aa2cdc3ae875b098e298c37987ef03ea2ce41e2852b14be06a4278856100160a5c4e08627028a156c1f4836b092a0034001400b94ae000452e8005116e295400484c714c6001c13181f50a562ce427885611c2e06a417a8e590a7e14ec2858e8d14be173c6eb8d9b05da2f941eb840b08c233e465c813d0d9e124422f84351982296459b875d0eb61bcc3f78c7d1cd6294c63585cb0022000400288b718fa2f9463585cb14ae297452a8009098e298c00381f50a562ce427885611c2e39642858e8d14be173c6eb8d9b05da0f5c205846119f232e409e86cf0922117c21a8a59166e1d743ad86f30fde39ac46188eb07d223e447b88bd089200545348d8514da)) (q (ReplayFast.packedGroup 3 0x295445b80048017001c00680050016001c00487b314c6296406b8a5314c2000413084e709ca2afc114825901160782006ca5503ea295a005ca57000e00243d98a6309ba139c2708001000a29840058a5304522afc00b8abf02020962003c001000a03ac5308009000e0004002800d14ba098459c82eb0736098c1d583f70a0d003600480070002298c52b800514b211dc009400794c2001c5298a630012000400282eb0a860e6c52c800d14ba0ef4131846d052e295a006c00b14ad001e5308a550002001400380088017296414b80f90b75001e55f800709be040439840078a0e000e00b8b548003002400180050002) (ReplayFast.packedGroup 1 0x514c2002400380010bb609b413482eb0b660fdc295850d000613e2003c007001607d452b400b8016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400084004000000000000002000000000000090008000000460000090000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400084004000000000000002000000000000090008000000460000090000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400084004000000000000002000000000000090008000000460000090000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 31, 53, 54, 58, 87, 100, 103, 157, 218, 230, 235, 250] 0x400084004000000000000002000000000000090008000000460000090000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j10.mp hpred)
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
    exact (j3.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j6.mp hpred)
