import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1de3a4738a7)) (.fork (leaf 0xf21dc39867) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x103145) (leaf 0xc6d8623e)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2844e895) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xfc5f13e0)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ee3d479873)) (.fork (leaf 0x11318f) (leaf 0x146685286))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12781e)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x17a2ec568ab)) (.fork (leaf 0x16e2bc53827) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x111e1c436)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1de3ac658ab)) (.fork (leaf 0x19226444809) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xd5da4246)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x620bc1682b)) (.fork (leaf 0x14227c4e821) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10760740c)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1478de))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xed5d3254)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xb6565234)) (leaf 0x15e2ac5382f)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x11fe38270)) (leaf 0x2023846e8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 27 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 24 7 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 31 7 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x104a07) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb214424809) (leaf 0xce595242)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xde13c1780f)) (.fork (leaf 0x14227c4d897) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1025fd260)) (leaf 0x1b23544a855)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa25449815) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe6dc6250)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1d239c728e3)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x117e2826c)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19a2b44680d) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdc5b1360)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xf61cc35863)) (.fork (leaf 0x10e1a1) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x10d613266)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x7)) (.fork (leaf 0x1762744d88b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xf4de2258)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0xbf57723a)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x13b846)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1de39c53867)) (.fork (leaf 0x1021e42c839) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x15222414809)) (.fork (leaf 0x17a2744681d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xff5f725e)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1a228448889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe3dc037e)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da394668c5)) (.fork (leaf 0x1622a452889) (leaf 0x2b3))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x114e22442)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x15a2744688b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xd95ab248)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xa213c2684b)) (.fork (leaf 0x1c22844f821) (leaf 0x151872))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10a60d418)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b22e44c889) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xf0dda256)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xba56d236)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xf61cc31853) (leaf 0x13a844)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 25 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 18 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x18622c41803) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd1d9c336)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x131832)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ae2644b893) (leaf 0x1468dc))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xe95cb252)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb255d2b8)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x11be3026e)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1de3ac738af)) (.fork (leaf 0x15e27c4780f) (leaf 0x143856))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdf5b724c)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ca2b452825) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10fe18268)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x6604c)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xf95eb25a)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc357f23c)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x13c8c8)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 30 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 27 3 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d239c63867)) (.fork (leaf 0x104177) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc8589310)) (leaf 0x17e2dc598a7))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x14620c11803)) (.fork (leaf 0x17a2744a88d) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12f8ae)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16224447889) (leaf 0x147e88288))) (.fork (.fork (leaf 0xc214427849) (leaf 0xe2dbe37a)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1101a7) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x113e2043e)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d638c6586b)) (.fork (leaf 0x15623c45883) (leaf 0x13be704de))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x124898)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822844f891) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10960b414)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x10ea1b)) (.fork (leaf 0x1722644a889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xeedd63aa)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xb8569236)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xf61dc39833) (leaf 0x121e3c272)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 25 4 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 57 [59, 61, 25] (by decide)),(inc h 32 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1d239c72869)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x122894)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xea1541a815)) (.fork (leaf 0x17e27c4781f) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1035ff260)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe7dc8250)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ee3cc738e3)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x1378be)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3946686d)) (.fork (leaf 0x10f18d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xdd5b3364)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10e615266)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x5602c)) (.fork (leaf 0x1b627c4d893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xf75e725a)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0xc157b2f4)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12964b276)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x121812)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x13a2340e80d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1005f93f0)) (leaf 0x1ea35469895)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1288a0)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x2bb))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x1368bc)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19a2744888d) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xdb5af24a)) (leaf 0x3783f0600bd1682b04e03c))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822844e891) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x1338b6)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x2023f470881)) (.fork (leaf 0x1b627c4e89b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x12c828)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xbd5732e4)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x125643484)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 22 7 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 12 3 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1de3b4758ab)) (.fork (leaf 0x13224444809) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x123896)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c4e899) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x105e04406)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e27c4b893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xeb5cf252)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xb4561234)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x11de34270)) (leaf 0x1141df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x114a27)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x145683286))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe05b924c)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x110e1a432)) (leaf 0x1be36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2744d895) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xfb5ef25c)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xc4d82302)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x12d653278)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(inc h 31 3 (by decide))⟩,(bitC h 46 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 13 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 27 5 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 35 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ee1dc39867) (leaf 0x13065927a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xc758730c)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x11620c05803)) (.fork (leaf 0x1ba2f45089d) (leaf 0x160eba572))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xfcdf23e2)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e638c69873)) (.fork (leaf 0x12223c46889) (leaf 0x144858))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe25bd24e)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x17e2ec578ab)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x11361f26a)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x11e23445883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xba14426845) (leaf 0xd65a5348)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1622b41882d)) (.fork (leaf 0x1c22844f899) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x108e0a264)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1422644b889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xee5d5254)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x11b806)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x1398c2)) (leaf 0x2023846c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 6 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 25 3 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1d239c728c9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xcf597242)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xba1540e815)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14d86a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x102dfe260)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xe75c7250)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ea3cc728e3)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x118e2a26c)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xdcdb2362)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023e440879)) (.fork (leaf 0x16629451883) (leaf 0x153876))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x10de14266)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x4e01c)) (.fork (leaf 0x1762744d81b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xf5de4258)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc05792f0)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x128649276)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfa1ec3985b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x107147) (leaf 0xcb58f240)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xffdf825e)) (leaf 0x1ea3746a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13a2644a893) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xe45c1380)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1d22a452889) (leaf 0x2b7))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x115623444)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x12581a)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1c22844e899) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x10a163) (leaf 0x10ae0e41a)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13e2744d893) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xf1ddc256)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xbc5712e0)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x124e42274)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 22 6 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(prev h 25 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d239464869)) (.fork (leaf 0x18624c41803) (leaf 0x140850))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd2d9e33a)) (leaf 0x3703e0600b91682a04c038))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x105603262)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xea5cd252)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb355f2bc)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x138840)) (leaf 0x1be35c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xdfdb824c)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1131a5) (leaf 0x15587a))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x110619430)) (leaf 0x1be36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x73066)) (.fork (leaf 0x1422744d88d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12e8ac)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xc3d802fe)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x12c651278)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 9 7 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 24 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 13 5 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 27 4 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 35 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1021e43b839) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x120890)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x12222408809)) (.fork (leaf 0x1ba2f44e895) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xfedf625e)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14224446889) (leaf 0x148689510))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe35bf37c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1722a453889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x114621440)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d632c5586b)) (.fork (leaf 0x15626c45883) (leaf 0x1418d2))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xd85a9248)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xba15426845)) (.fork (leaf 0x14227c48821) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x109e0c416)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1722844c889) (leaf 0x148860))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x12b8a6)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xb956b236)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x122e3e272)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 25 5 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e23a472869)) (.fork (leaf 0x12622c41803) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd159b244)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x4207c0e81b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x103e00260)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x129822)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb155b2b4)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x11ae2e26e)) (leaf 0x1c237c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e23bc758e7)) (.fork (leaf 0x15e27c4888f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x12689c)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x154878))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x134838)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x5b036)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xf85e925a)) (leaf 0x3a03c0700d119c32048050))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x11e88c)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12a64d276)) (leaf 0x1da3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 23 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 20 5 (by decide))⟩,(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 34 7 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf61cc3585b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xa212422809) (leaf 0xcd593242)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1308b0)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x102151) (leaf 0xe65c5250)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1d62bc568ab) (leaf 0x2bf))) (.fork (.fork (leaf 0x10716d) (leaf 0x11762726c)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15a2744680d) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xdbdb035e)) (leaf 0x1141bd))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x20238440861)) (.fork (leaf 0x14227448821) (leaf 0x152874))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x10ce12266)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x5)) (.fork (leaf 0x1762744d893) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xf3de0258)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x11d80a)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x126645274)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(bitC h 53 0 3 (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 12 4 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3ac658ab)) (.fork (leaf 0x19224444809) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xd4da2246)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x15a29416825)) (.fork (leaf 0x1822844f89d) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x106e06262)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12a8a4)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb5563234)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11ee36270)) (leaf 0x2023846f8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2023c4778d1)) (.fork (leaf 0x10d18f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe0dba24c)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1de39c578a7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x185703604))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x11161b434)) (leaf 0x1b634c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x2402803004003004)) (.fork (leaf 0x1ba2744d81d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xfbdf025c)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x11f88e)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x13d84a)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 31 5 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 13 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 27 6 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1de3a473867)) (.fork (leaf 0xfe1dc39867) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x107145) (leaf 0xc758723e)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2844e88d) (leaf 0x160eba296))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xfcdf225c)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3cc69873)) (.fork (leaf 0x11518f) (leaf 0x146685508))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12789e)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x13583a)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1922a444809) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xd5da4346)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xda1ac1682b)) (.fork (leaf 0x1822844f899) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1328b4)) (leaf 0x1ee37c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x2023e47a8d9)) (.fork (leaf 0x13225c4a889) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xeddd4254)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb6d66234)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xea1cc31853) (leaf 0x139842)) (leaf 0x2023846e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021f43d875) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xced96242)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x7a0d40e815)) (.fork (leaf 0x17e2844f88f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1025fd3f8)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16a2744c895) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe6dc638a)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1da3ac728e3)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x11862926c)) (leaf 0x1ba3544e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xdcdb224a)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023c440871)) (.fork (leaf 0x14e29451883) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xee19c23827) (leaf 0x10d613424)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x87)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x159eac556))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xf55e3258)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0xbfd782ee)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13b8c6)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 23 4 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce31c53867)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x101147) (leaf 0xcad8e240)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x19222424809)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xff5f73ec)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe45c124e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1722a452889) (leaf 0x2b5))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x11562326a)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19a2744688b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xda17426845) (leaf 0xd9dac248)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xba16c2684b)) (.fork (leaf 0x1822844e899) (leaf 0x1518f2))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x10ae0e264)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2023fc778df)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x109159) (leaf 0xf15db256)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xbbd702de)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x13a8c4)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 25 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 18 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f23a472869)) (.fork (leaf 0x14624c41803) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xd259d338)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14e86c))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1318b2)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xb215422815) (leaf 0xe9dcc252)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb2d5e2ba)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x11c63126e)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1de3ac7386f)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x144681286))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x14227c4e89b)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x110619268)) (leaf 0x1ba36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x6a054)) (.fork (leaf 0x1422744d895) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x12e82c)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xc357f2fc)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x12be50278)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 30 7 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 35 3 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d239c53867)) (.fork (leaf 0x108177) (leaf 0x13e84c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x120810)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x18620c21803)) (.fork (leaf 0x13a2544681d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xfe5f525e)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a224447889) (leaf 0x148689288))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe35bf24e)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1161a7) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11462126a)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d638c5586b)) (.fork (leaf 0x19623c45883) (leaf 0x141852))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xd7da8248)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x20230440841)) (.fork (leaf 0x1c22844f891) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x109e0c264)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x110a1f)) (.fork (leaf 0x1b22644a889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12b826)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xb8d6a236)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x12263d272)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 25 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x2022043c871) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd0d9a244)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x13e25c0f817)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1035ff3fc)) (leaf 0x1ea3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1aa2744a815) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe7dc838e)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb0d5a2b2)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x11a62d26e)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3945686d)) (.fork (leaf 0x13e2444788b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x12681c)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10e615428)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x5702e)) (.fork (leaf 0x17627c4d88b) (leaf 0x14a864))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xf7de825a)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x11e80c)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x129e4c276)) (leaf 0x1e63ac71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 23 6 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd212423809) (leaf 0x121892)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xda1341680d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x130830)) (leaf 0x1ea35469855)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16a2744a893) (leaf 0x1458da))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xe5dc4250)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1762bc568ab) (leaf 0x2bd))) (.fork (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x116e2626c)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x142854))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xdbdb024a)) (leaf 0x10f1bd))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xf61cc2d853)) (.fork (leaf 0x1c22844e891) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x10c611266)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x20238460881)) (.fork (leaf 0x13e2744d81b) (leaf 0x149862))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x12c8a8)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xbdd742e6)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x125e44274)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 12 4 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de3b47586b)) (.fork (leaf 0x15224444809) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xd45a1246)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x7a0d416825)) (.fork (leaf 0x14227c4e891) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x106605262)) (leaf 0x1be3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12a824)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xb4d62234)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x108a0f) (leaf 0x11e635270)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x2023c4778e9)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x145683504))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe05b9370)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x17e2dc578a7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x11161b268)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x610a212422843084)) (.fork (leaf 0x13a26c4681d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xfb5ef3dc)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x11f80e)) (leaf 0x17a2e45a835)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x12de54278)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 31 4 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 13 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(inc h 35 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d239c638a7)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc7d8830e)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x12620c09803)) (.fork (leaf 0x17a2844e81d) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12f82e)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14224447889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe2dbe24e)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de3ac578ab)) (.fork (leaf 0x10d1a7) (leaf 0x15787e))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x113e2026a)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d638c658ab)) (.fork (leaf 0x13623445883) (leaf 0x13be70280))) (.fork (.fork (leaf 0xda14426845) (leaf 0x124818)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1622bc1882f)) (.fork (leaf 0x14227c4c821) (leaf 0x150870))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10960b264)) (leaf 0x1ee37c6b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722644b889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xee5d53a8)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0xb7d68236)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x12163b272)) (leaf 0x202384688a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 32 3 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021fc3b83f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x122814)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x13a2540e815)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x102dfe3fa)) (leaf 0x1ba3544a855)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe75c738c)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1de3ac738e3)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13783e)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1da394668ad)) (.fork (leaf 0x10e18d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xdd5b324a)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023f44087d)) (.fork (leaf 0x15629c51883) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x10de14426)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x4f01e)) (.fork (leaf 0x17627c4d893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x12d82a)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xc0d7a2f2)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x128e4a276)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 23 5 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1ec3585b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xcbd9031e)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xba1340e80d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xffdf83ee)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16a2644a893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x128820)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1d22e454889) (leaf 0x2b9))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13683c)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15a2744888d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12589a)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xba16c2a853)) (.fork (leaf 0x1422744c821) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x133836)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x2023fc70881)) (.fork (leaf 0x17627c4e89b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xf25dd256)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xbcd722e2)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x125643274)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 22 6 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 18 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d239454869)) (.fork (leaf 0x18628c41803) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x123816)) (leaf 0x10e1b9))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1422741081d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x10aa13) (leaf 0x105e04262)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xeadce252)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x11a804)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x1388c0)) (leaf 0x3bc3f8700df1b43384f05e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1101ef)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdfdb836e)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da394568a5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1558fa))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x110e1a268)) (leaf 0x1be36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x79072)) (.fork (leaf 0x1ba2844e89b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xfadee25c)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xc4581300)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x12ce52278)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 10 0 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 16 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 13 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 35 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1de39c63867)) (.fork (leaf 0x1021e43a859) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xc9d8c240)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1322240c809)) (.fork (leaf 0x17a2744a81d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xfedf63ea)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1a224446889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe3dc024e)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ba354668c5)) (.fork (leaf 0x1d22a453889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x114e2226a)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19a2444688b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xd8daa248)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xde19c27847)) (.fork (leaf 0x1822844f821) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10a60d264)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1b22844c889) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xf05d9256)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xb9d6c236)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x12363f272)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 25 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 18 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14622c41803) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb613425843) (leaf 0xd1d9c244)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xba16c0e81b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x103e003fe)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16e2644b893) (leaf 0x14685c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1298a2)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb1d5c2b6)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x11b62f26e)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x15e27c4788b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xdedb624c)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1548f8))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1348b8)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x5d03a)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xf8dea25a)) (leaf 0x1101d1))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0xc2d7e23c)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13c848)) (leaf 0x1ea3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 23 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 20 6 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x102a03) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb212422809) (leaf 0xcdd94242)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x101dfc260)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe65c5388)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1762b4558a3) (leaf 0x63e))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x11762744c)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19a2744680d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xdc5b124a)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xee1cc33863)) (.fork (leaf 0x340380600a113826048020) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x10ce12422)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x85)) (.fork (leaf 0x1b62744d893) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xf45e1258)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x10813f) (leaf 0x11d88a)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x126e46274)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(finish h)⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 3 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1de3ac718ab)) (.fork (leaf 0x15226444809) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd55a3246)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xde19c17827)) (.fork (leaf 0x1c22844f89d) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x10218428821) (leaf 0x107607262)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14785e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xecdd2254)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb5d64234)) (leaf 0x1de2c4578ab)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x11f637270)) (leaf 0x2023846f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x11018f) (leaf 0x145e84506))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe0dba372)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15687c))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x111e1c268)) (leaf 0x1b632c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x640a813024043084)) (.fork (leaf 0x1422744a88d) (leaf 0x14b866))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xfbdf03de)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xc658523e)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x13d8ca)) (leaf 0x1ee3bc748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 31 6 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 13 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4c609882168863069c10b442f8d26225c3f9442d8b4a23ba1d5c3ab11e510ae38985ef09be124a214c279129e09d2213c5e911ed108e26088ec883f1694474422d845a089c10844198e9206843a7441791da22dc30744118afa084a207c69f0e9110363a889950e9d05de0bb88ea88171f8c3f28212880b230447643c58eb20f121edc31105ee0f4615582ad04210eae1d58733078b1d7410b43bd880a18521d8c691104a1fd21d7c6f30dee084a1d5c8f30e5e069c39943a585460a7c108439f91ca0c741c9c08301890246472831d01220312154c2a9054e08421c4c27f050a08521c3cd8f1b3d0a461488bce86ff0a445e6437d85222f2a1bcc29117910dde1488bc6849f093c5724367849e2b8a1b1c24f15c10d861278ade86bf093c56e426384c62b5a1aec26315a90d6e1318ad286b3098c568435784c62b3a136c26d15710cfe1368ab6867b09b455a433b84da2aca19cc26d15610cd60058aa886670a545284331852a293a197c29514990cae14a8a4a864f09a4517428b8516287a190c28b14390a3e1478a10853b0a3c507425394020a7412989f286330a744f7430591c61612177c8e308f10b76471847685b7237c23241ff91ba07fa16cc30905ed0b5e2a4854b12050b5634788250fed014e02980510a5619c447542c78d1e209435b429b97c21a8c5f14291978600045e2417382e623aa144ca271452024e255809311e509b6556821d155d098e5658acd024f049c2c088ec824f23ac09388ed0b0623d2128cabb127a2af2127cad904422b6a126c4e511dd091654c8a9714d624dc536400b80162a4c540400b858e093c14a8a53052629141488a3505162894144824d04a2098c1368245001636746cd89b48017002c4e14245848a2742136c26d13b5098e13189e884a309444fc424d849a2822144c289142d093e14a829304d20a2c1478a6714d2295c5288a41148628e45188a1f14220a6c129824f13e227cc4f689e101de277a14dca0113fa0a6a163c295052609a453e8a7f14d629b41608a6314a2290c5178a27124e28a2160ca6d14d629544988a56853b0a744ee821913bd0a7612789e0853714944734295948e087c524429384d20a44519426985260a541348253049e280c50289fd13e227cc4f689e101da277a14ac28f14250a4e1458a2085230a44147828914290a461458a22851f282c0018a0c8517286410d8a1a851309341348a06849b094412689f684a3098c12889e684c709b413189d884db09b41448d9b1b3226ca144c00b138109b612289ce84d3093412989f4849b094412689e484a3098c12889d684c7098c1348d991b2e26c2134c00b137d098e12289cc84a7093412789e2849b094412689d484a309441298d971b2a26ba129c00b1379094612289ca849f09344e9824f04a2364c6c889aa84a3002c4dc424f848a271a126c24d049e36546c989ac849f002c4dd424d9392091647089c4801723744db4009801225a4005423f8012259c00542378012259400542258012258c00542238012257400540078012252c0054005800a244c0034221800a2444003421f800a243c0034003800a243400340018002242c001421d80022424001421b8002241c001421980022414001421791c6237c47f421591c2237447e421391be238c47d421191ba238447c41ef91a6002a0f6c8cf001507ae466800a83d3231400541e79186002a0f2c87b0015078e3e3800a83c31f1400541db8f86002a0ecc7c10015075e3df800a83a31ad400341c98d66001a0e3c6b1000d06a63578006834f1ab400341a38d56001a0d0c6a9000d0636353800683131a9400341758d02000a0b8c67d000505be33d800282db19dc00541698b2e001a0acc595000d05562c98006829f163c003413b8b1a001a09cc567000504de2b28002826b158c001413389a2001a098c4cf000d04be2668006825b132c003412b8992001a094c4c7000d04462628006821f130c003410d8922001a07fc48f000d03f6246800681f7122c00340f98912001a07bc487000d03d6242800681e7112c00140f18892000a077c447000503b6222800281d7001c221800481d3001c220800481cf001c21f800481cb001c21e800481c7001c21d800481c3001c21c800481bf000c21b800081bb000c21a800081b7000c218800081b3000c217800081af000c216800081ab109c00440d388220022068c40d0011030619e800881770ce400440b9844a0012058c221000902be10f8004815b087400240ab84360012053c2190009029610b8004814707bc00040a183d6000204fc1e9000102760f380008137078c004409983c2002204bc13b0009025609b800480ff04d4002407d8266001203cc131000901de087800080eb029c0024073814a0012038c0a3000901be050800480db027c0024069813a0012033c09b0009019604c800480c7025c002406180f2000202fc0770001017603a800080b701c4000405780de000202ac0670009013e0328004809b018c002404980c20012023c05f0009010e02e80048053016c002402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1264249423f847e234203dc21b010201ea255c21b09aa13ea225c8e509ba12aa224c21b08910fae22588e683bb0c9c0ee42c7800a0b1a0b1c5d103222a6454b85470a82153c08288e482c323a40b0893b02c50f9e47b83eb12b60f9a054c21f015118361f588f687c70f8c47b43ed87da23da1b4c36911e9181e30b88ec8c0b184c47646038c2a23b22f8c61111d90ade15b88f28bdf000434145ed844a21fa2e7c81f11e9173640c88f4846f08dc46345c5800a1ada2e0c81511e916fe40e88f4884b08fc21240c9819223922dec63f11dd134e10f84d28b671cd447945a98e6223ca182c127060907c600081f08b4f1ccc47945a18db223c22ccc6d711e1044e10e811285730ae447942bb857623ca15fc2bf11e50d061118340857b0af44794597843601ea061c0c311c9033606688e4818b031447240c7818e2392065c0cb11c9096612c88f080570864015417982f223aa12bc25711e10dae1b588f486e70dcc47a437186e223d21b7c36f11e904f6110813c82cf059c474459582c223a2035c00300d505760ae88e882cb0594474426184c223c212fc25f11e1096e12d88f08b271b3c47845918da223c22c7c23f11a1163636a88f08b13223447b40098012235229ac88711ed14ce44588f68a63222447b43e587ca23da297c53111cd14b610d84928a5714d447344618a56239a19ec53311cd0cbe29688e6807f14bc473403d807e00f4478846111d10a3e19e832f15422a8c1228589065e2a841228a9715322a8c2a08a83150e29c41478a55049a295a2c4c8e515022a1c538828f14aa02dc52b432f865e2a022c2cc85089a321a0afc15f11d1160e2eb83c48b032c6c2e78b1c8a8b15144ff432f865e2a2a291c5231ac515ee2918d6085130a24515451b8a3628ea2bac8f30d261e7c39745738da623c22b2cd3d1a7e15941da88f48ae3083c1d984ce8acf23cc188831711e21a4c39b45659a7a21cc69f4563986a0a1c61b455d96da18945b7455b990a1d7c643455996da18a45b745558f62239a2a9c8f104b202b412d4551874a0c3417e454f8ba6066410b854b800a08522a4cba9064e2e9a290c60f11d913ce17a892f05fd097612e88f088cf1d6c3ab890288ab2394066891701911146181832505fd105e47684bf082d0db61d6814307150cd636084550da10cc62d085a904250cb64648466864f23bc33788e685830cb44738295897e14aa149c45111ed09b647880fd021a1b3a134c2c90ebe23ca131c5b90b76084a128c36d11e9047608e857111d1093e37f86fb042502f661a8297186d002e1288549049e098c1458ac904da0cc4193800b04d20a4c14a8aa915560b0419a8a5714aa2a6454b8a27145202f427988e4866b28bc521833514ae2a6451c852111cd0cd65288a3f149e299453c8a81151d0c9e1938a5f066a091453a4331866a09141988a791522002c55545498a3a2bc2128cb0516061524579825115e915261458ac506ba0d9c19fc51d15dd0a2e19f8549065e2a44145833114f51526553832f15162a02197c28b14ee29d4160828f84a6296a145c253064e2982129c32f0a92152c145828f0a8a094a2a5c2891459152628d8a3c8a8b151447389fd08e227ea2a2c8eb13fa01644fd4543976a001c5db453797de00145f8452997fa08f45ff452791ce32fc3da8cc08a4b149469a88691a65149647885251a6621ac69a452591d234cc1cc8d348a47357c0f68d5c8a3f35fc11f8d808667361c0048d8886630c9c53283330a360a4c52043278662147c14483268a3f146c51f4289944e0a24472808f1451147657385bd11dd0a6e5f18be10536083c47a417b824605fc0bd41c596da07145b7451b946e108c51c4519952e2a642ae8557042d145e47b88990bba223228ac79b0f2a240a27ec1ed11020fb227dc701093a124a1bdcd1306f6345227cc7f713261fe227bc72d11e513d64c3884e87d30fa447b44e58cd214aa26fc8f711661f6c44343fb8faa1f5c10941ed91360fec47b411191ce14bc08881db8a76085a0b6c1db02da07b448144db86a20d3c10844d1871a0e3c48044cf84f61ed447344cd8dc21bac10b44cb91e61ccc4c987348223239c29781110a5513261c4825a898f1cbc47944c5811a0312261cd1310523452260c76d0ede085a256c373127e0db2255c49d0a2d128e2f385e50d72084a250c4d90f01126e31586271205124647786650bd218fa226c7690eca085a016c02d089a23ba247c7df0fba084a246c6bb0da1122e5908b3689131a7c243c75312de1d3209bc13711d9121639b88f289031d4c4b8875088571254215417d91d605f449f817688f71b7423d447f9a8e08946a4447b8a7e1f2223cc2f912ae0bd223bcc5918d911d66668223199d11966b4846488e725641f544698c3223b2221c4431ae511962218d7088c7208c410890288af22c4454890288a30fb44a483e2889f206c47a41a991e206a40e486ce889b1694474444b89f214042984431825a10c410b444989aa124a223c3ad04ed10c64788431038e1b3a222c3f907d110fe45e843e886304b421844439ada08dc6b7443b8876239a220c5f30be2084a21fc57f0c1d10d63868434887b23b43828417116e106430a813b042d10ee29589730a5910e62f785ed042504de09b81350c3110de2bd8212886b1c2c109417d82fa23aa219c6a311e9) (ReplayFast.packedGroup 6 0x329a3cccbd103f62f4a3cbc0510d95083610681f08f2b03f407a832e8f270f143a74791861a0bda3c5cd0b1a391e1613482148eff18e431784430c760cfc23283668ef303ec086832e8ee7188410b4771824e0da23b7c2fb12aa0bda3b6cb4b16c11d462b9898f0b1910660e887508263239c25f874f083204c4297475f8c4212dc30141598fe605643fd475b82d2053c303403f8a5625bc01f474791e2215c39cc69301ff164407f85a08e6f215c3e586e0896b239c29c84b50a5d1cd61fc83e48e6723cc34988a7098d1cc6478845b10ce1642397c4bb0a591b8636886e08dab1b54476457591e6229c2ba4697816602d410841fb8d2e07ec479472d91e20e4401d82588e4302cc05a86b28e3315e4303471590a6213a389c8e5006a042c0634711930216f2120c19d033609022d7c5af0b56084a0a3c14704211bf6481846310c21fda2d1c5a30b3e084a37dc02f09890d363f588f7069a1f8447a46ef82321bb609281128dd7239405986b68dcf0464371c13f022504be094812f0a5d1b863fd87f90d1e15b410b46dd8f061e3423146d98f9e1f4410946d78d1217ba36ac4b30c421b4e234897f0c051b464128827042d024e04988e48d9f23a40c1803902c11b361fc81ed0a6100c611880b50061131647281cb09891b2e01780b5028200aa364c8f707f206741f446c38cca23b235bc8e50396020406246b58cc219042de41d583aa16f2359c34b06920842358c15d1282057a357c1670d5b05fc0c18214895b12b447a46ab839e12420a6c8f7112e1f4c298403180620534015465189ce14b2191c3230f3e23ca120c2410486084231bc6370f160c7c47946378f2223c2314c59b11dd189e370828711e11896472810501120322264cd170991186e6778d088c3333bc681437999c232d41bc46179916327a30ac35918f5184e6308c7a8c23318463a460f987631422b3c29b184915866088c248a87304461545298a8614a22a7cb73170d15265b98b8c88f711ec5ae4545968e2d7229bcb4716c50d7e1af8b3686730ce4589452795f22c4a292c3391619148e57c8b0c8a3f147c3148d048a3f148c28f862719c5148e2938cf08a3f147c1bc8625196d147e28e861b194114761bb861919190dde1ac861718ed0d661ac861518c50d66190861318a50c86190854918790c8614d8537184d0a6e14d832106b20ddc5ec429b8536304a190c51d064218445cf451d8a36183c5c4451b89f6159c5ba44fb88f615145af447b88f614945a4447b86be147c59c435f86ae1474591435786720d7c587433986ae0ce457d42238f32088c23d44838ba206442a7442b843612bc21544218f76120a1ddc8c90c6d0cde464856085a70cdc169439d87760e72101c3bb04051026210840884a7094c328429d84a62a1c14e851b153d0d5e129835709f62a2223fc47f0a4518f623f863c8c7318e431e46a99a22348a353cd0f1a451a966888d208d47343c690469b99d233f2342cce919f51a0e655837e8d03320c64c467f9902326233ecc83192d19ee6408c968cf3316463746779862311a33acc33189119be1b18c1c85232e4c148466b972a0a4232ecb6916fd196e5b58b808cb32cfc5a9400b80162cba32ac00b16591946543835684a719441298a5c8ca3296453943339aee0cca1b3cd7506650d766bb8d7a867f35d46bd428b85162c5a18cc28b1629002e145800b16310a3e18c8afc8517194419f836706ba0a3c1458ac68ca30c64580463f86322bfa199cd790665110e6b584428a47356c291463d9ab2148a2bdcd570af518ee6aa857a88ff34c423f46399a5e11fa26acd2d09a918be69584d4899334a4264462b9a4e1322314cced0a4f189c66f437f997a0dfa1beccbb06f911d665c84750a4e331a23ac47519a9189e31286271966149c661462788ea3342312cc9d0c37322430ccc730c2f317c30acc4f0c2730e42a4cc230a6f0a6c607436397be0d8a1b0cbdd06c10d6e5ed835a8a532f5c1ac429b86ee14a429b8bd505362f9229bc53717e514a62948c0085232e94148433b97460cea195cba10655150e5ce832086ef18441bb8543173615245d545438a862ee2308cb850c1f2dc42b3cb5b0a8b2d14292cb350a3f2c7c28ecb0b06bf0ce457b4357953a0a7219cc51b0a3a0d7c1ab8abf15360ce228ec51d15d1146e54284fb94b229ba144c9ed05110e1e4f5828886670e1c199851f1b090cce1998d8c870f0e1c27d851f1b0513ee1998d8a88ff11fc6a285251a7511fe23f8d4e89ab13546a185251a71135623f8d4c899313246a085251a6d132623f8d4a86ff0dfc2938cca86ff11d466c437d86fa149c664437d88ea335a1bcc3790a4e33121bcc47519a50d8e1b1837905362fb21bcc53717f50d8e2948c0886c30d841b1829b17d50d8e29b8bf886c314a4603435b86b60d8414d8be886c314dc5fb435b8a5230121acc35906b60a6c5f3435b8a6e2fd21acc52918050a4614883590a922eca1acc54317810cee1bf833b0a922ec219dc543177d0cae1be832b0a922eba195c54317790c861bc83210a922eb2190c54317750c6618c8363051e2b0c1ad43198a3a2bb214ec29d06c20d6419d8ac0853b147457542898656146c1448321053a0c642a2445d88ba00f4472431399620c4c65741538f6a239a0a8c15111e2054c04a84c889330c342b344938436))) (q (ReplayFast.packedGroup 6 0x18ca05bc0b7049a2392398c6930e6113d61fd84f492631a0c342492d8b6223ba495c6bd11e124661ab835f0916061c58344719232156c479405980b211c4475406380c6019c0d841ff83f607fa493cd191a36130c6808618924b323c491c8b1194611d248fc46309f120b64168d14923b01bc03a81b080d301a403881b08b072c6c58e85d50b051c962f385e504251c8e39187250fe5246664282cf190d2206010801f0f6e239444488e690c333ac6798d0d0d5218e4221886108ca18ec440862e922f1994473458f9142163a3cdcc7d0f360df248ac3fb12271a2c2f746178c2e0de2488c6c504c5243e477865f0c8a16f20b2c8e902ce246c0b2490d861223ca065c0cb11c9242e2b788590fe524260588214920f06b403681b28173321405c8c86920b23b45ab855d16c22dda0bdc17b11d50dc6472803b0396030a1b4c2a107f20fba055c36901560dc237dc8e5061a239405a86fa91ff23b420c87c7026110fe21f88ec901b1c0c38382128c671c1c25e852c8ab32db45b785590c66240a153c2a703ee089c3d1443396fa2d5c5b04381901a1f4410b425d87022402107c20f0865065e478825d129a096a026c04d00aa030a0c9c193032e240247ecca71a160df447dc8ad19ed218e32588630b1d23e64a682ba91c7129410b4383870620a447a48e189e213bc10948df8c6e1e1c15d48db823a1fc246cc5e90d2b22dc44841fb83f61a5447848d78cca1482049c8f50b9e25f42e6408f811e024a0afc8e90722057a46ac83700060852469c7f512ee1fea468c5e9116a22420afc03b02bd233e34f85ee919b226444846a18d3e1a82465c119039606b201bc03704291b5e35c86d68d431a841b4429983a606b201bc8f105320c7401b825a8e5f1f3445988908c1b1f3430646c981160aea306c8b3086a224229cc30d054a1dba0e3c5a101fe071c10b44e989d21cba0ccc0c500d2031a0c8cb1b163a06440cc821483b714e40ed407982be01e42ca407d835a01f40d843ed91ee0fb41a886c909b50fb647b83f90c1a0fb40cd82a88d930aa436448c9848a2a02463c3a50f21206e1fc82b68eff23ac091817f02f11596479881b0b51147e2b28d0d0d5222043bf428f85122c2447588e915ea061c1478b1116490e1e2b2877e86270c4c1c380410f320a2428f468386261a0a1bcc38706260de2264c565099118ae2b2862a88eb0c4c23a463f851218fa294c7990a510a6e144879900820a6c615435b8f320d6a28dc2890082146c5c643618f320d82337c7990cdd0c661448318918b0a24147433980820a2419c428b85120a2a1acc0410f320a241ac8c748acf010414487990acd11ee144804108f513ee144804109f50dde020879905120dda190c04105121e641908c508a4b0104144852491870104144851b170d0d7e144804106bd0d5e144804106ad091614480410489196600586588c2b0a243cc80410c2918e62b2863888ff159423f463d8aca18f226ac56509a918be2b2862e8d370e1c34d4685870e1a121bec31306f90dfe1898cad06fd22c61c38ce4915b0e1c67344e189ba138410948a98b6223ba452c85110aa240a44dc8e701ca11b4088434190f60d0448040cb8196245406445a78b52263c2d3488d815e0852119cb6d03862dba117c22f04660842445c8f70bd222dc29a48899532150454b488791de260424848819a3a347c2618d011a0d21fe68988371a2921f6020828906ae122c1af8581161121ee1408283120121e61c4820904f51316472803b063a131243bcc211886311443ac563185221ce6058c1490d730fc62085631816158242ec4430c76119443047eb8be2262429042538cca179c12947bf85fe1dbc11a86968f7720a41c288f48cab215c4274571899e15c4219400b851219543dd8b0708ba217400547bb8632002a22ec18715e50e1e66d834d19b90a2655d811d15790106020828908ba0e1a020c8e900820a243f588e508be0e1a020c8f1070e010414447998f321efc4784313996232bc43383130f7623c2433c31f11c921866be833290bb0a3c145485b89d212e42964853874e0e2a424c58115e9210e6108c28906f20dc41a82168ebf1d7c47648398fa6224240fc8b711820fb2017c02f005503be07780ed08c1106629780f708c1068e0d18418903b239c29c84b30a55206e4b68484808b239c29c84b30a5d00b6016804500551e9e1d4838a889312e4224423f90b608fa3d1c20b03e10c7e3d187a7063e23c23d1c7a311e500ce019802a817302e416782148877239c25f843a90330a3410a4817916e12fc3a448159a0e34620c7cb1b031e2c72406cb6d0c5a2dba3f6c5811612148a14ecc6518f2323a129c4b90a410916129824505391fae1c3803d05111fa660a8c288bab2c6c2ea8b1c8fcf344c41b8d148fcb032402480c4830f2c6c0c38b1c826704cc476425191ea09444a783708fc733cc68347e18c62085a3efc33f06cd1f665a18b4a8fa32db43188b6e898332142608c868f93041c10a47c78c0604ec29044c7890a04b426347c58d26215c0ac47c38d0e17ba3e0c23b046a08423dec7bd04251efe5e8869517a51ef600082108f7732bc1918cb0826712dc3a781330c051ee645b84bf082e04ec30147af8c3a1eba38cc8ed0c3e1c623dbca99152e1ed6082810b04291ebe31189028f5731f4649479b9926) (q (ReplayFast.packedGroup 6 0x277634887fc889310e422449db88ca13242bd49d982a61ec427949d78d3a121a4e2c69309ed26be2f389ae8e672c1c39988ea935f12f44b147338a4a26ba265c3c5094a132a254c4a90e65117e22f89c38f3a1a4c2c8479988fe15ec3cc49b980e60852456c19b11591cbe37a872e935f122c424837890d7308460b8c2910d500263d98008893b1274224498d92520eaa2e8c5d10ba6085a4c4cb6d137a2dba44dc1db113611b44b7c96f0a5524664a987b10f0122b608c81128e6b23dc15087348fbf087c10b4799888611943ef463b897e22f44b0451f8c76119228ec9c51162263428f43b9938a270c4c44379937226bc48c4289938626e44d783b88083270c4d789b9115a0de43cc80410512147464f4861938a218243ec9b9135e21f21c3c9c5070d0c4e4dc89af138622b4189460f9386183a14dc9b9135e22b414d451b935e26e428d4679938619e223bc9c308ed0ce64d7833886b3270c4d789b9115a0d622b3c9af1372159a23dc9af137211ea27dc9af137213ea1bbc9c3137226bc45683768a4b26bc29248c3935e26e4461435f935e26e41af4357935e0d5a122c9af0489122e4dc848a8cb326e432c400b9372002c59f8b548c2b270c4dc89af115a1852221c9c5088511964e2846493ab270c62a49d393722cf24e8c9b9167521764e18c568e671e74399457791ea15dc41385be8ee7187c3b9472d91e20c4439643219372270c4d78c21064106ce4e2863d10b90256474811b02ca02540d949cf9326087c41b49cd823a1fd44d188da93972de45a185449393087c26649c7912e02344794951837624022a4c5490655095e4a8825682fb07b434987fa809f010c027817c82431f4c32a41158242045408949c59aca074c6b349c39896270c62586f91899270e47982a5189910ce5b384329383135c47349bf91e209b408689970b3126f60e181bf042916de2db814511d526e65988b330bd723bc2f588ec8c4f30d43138c3686470c8c47842bf9a0e323c15f4399873226e24ddc8fb1a1526e641287fa828f05240a349b78ac207462a78528812706340e48092834306840e88092936b0abc17a490d8e1e1c1437a890d05f926ce1d6823904e10c7e3c7831f05fd26c64d788e7150222241ab48c9919226be52a80b714ad26b623a8c2c935723cc3ce84a909ed269e35d86c10425268642b87fa8bbf177c2f08212933b0e240dc887a8eab12fc3aa4995878a1cf439f84188b7f113c4ca85be933704743f94307864a0c1c17c497386562ddc5c542bf924633ca037c2b700de0afa1dcc8ad07720a243cc80410a3a3292195c8ad065514a64568528867722b419d466b915a19aa148c8ad0521159e4568566864322b419047d989b21e3c3c0471f90d225cc4784287850e096a1fac31d11e50fc61f883f50309128e35f84a28d2b1c1434a471d96f610cc2ae87d8825b04b438f871d038d264e1c187bb0429263e45e84bd12c1175e58d85d7163926366758cf291ab1eec46a442587ee10924c4c8ad19fe23d429b8b7717160cac60a8c29187e31546328c79191e248c4588d0b0d5215142a785290ac2183c308861719ea341c68f862f08fe110c3ef84650af618ac2618d18930f30d461b80bd10311cbe44b872e8c9f190c327890287570eac4794985800a085a46ac38311a91d4e1e28753096e10324c1c4bb08c10eae47183aa925323cc3ac892893031b4434e85ce92fb0e24223497b802e00441e84977986a133461b49738732216447448ad9732073c5cb428b915a0a2c4a38b1085170a2c594494796362c745848947160d1e4615087908a9b07b444b82ba8a8f151c2a6821692db16c4477496b91d200f40e58166805300a40b34969897e23fa366c7d30d99259e25f841891bf1e1c31b88df015e0ada1c9c8e504221a5c1c94207840e07c24b2c4e709d6084a0c2c18503022402220c7d3088222424b1c49d0a5925863a489990e95257663e8d0b192624fc47d495995ea149c4748b25164e061c58385228dd308a437449578cca135c297460b8e16103a304c60b0c1123063d8815305f1016602c88e68b8323d42bf88710b81182647385790c12230249bc08d035924a634885648ea70f1410b869d0ea523060ed852a8dd30c2417f4203836624a40da41ff840607fa34dcb6d037e2dba32dc65b16ae2d92342cc35186e158c37488f08d071a0c34d437f86fe1a6a1adc37f0d090cae195835a86330c6459448ad85162caa34dc8ad0d3522c64568cf886c70ee46458ca486c30d843cc8363183d195e1b08c1a88eb0d8460c43b988ea22c21becca906f90ed61da88f510e20ee447541d3918223b20e7c1cf11d2074c32b88e49267005449b491581ba245246ec0dd1265177637a85dc9137038c44d47b98f7223b235ac6b511dd1bbe2f0849f0ca113a609f86ee866b0cd447842a786920a9a1bdc70709d109766898d1506f609722d3c5a711e5125e2ed8497095e14b2129c25311d91d463a888f08e231c4447741fd83f623740fe45278c7e149a126c5db04991fae3f588ec92a71b1c3628212929f1a4c42b8590913b22742994347916e14ca1a2c345068e08424a6c8f709b60f924a5c4590b31250e44b88f692831a4c478493f994e0df249ec051005524e61cb8424926f1acc3d149358dea23da499c0db0de61a7c48a45dd913a177434a424d893e) (ReplayFast.packedGroup 6 0x30d44214837883204bc41b40ad825e085a052c0a5015a09da432c35113511bf637e88650dfa22843f942d79042208c16b4a9f80b2118254ec20f04ed2a6e1c8836c8fdb149c50987ed13a10a5633282948817102c4674a9580a200c2549c7d311b126a634b83da82eb14cc4d4853082e305d40b8884e95232ddc19d4a8f8c5a26144de497f8b7a17ec36945cf8e3e1f2c427444f8b9e25fc227457d91da22f42be4155904e055427c4a8d91da22f436089a70e4a15f44734a8b89ae26fa063c03b0622031a369c6d311d92a2625f86029357247410a4999933226aa543cc430cf1246e53588e511ce2a0448d8889150b07442ae899c950710e409c841688f7267423d855d03a125060bf81648b2325042c84a2f8fa2120e1198482943f24ec0664983894e13da2b2c987043e25da1d5c56507551e8e6108563143d1a3611a87a28acb1a342b2435d8702000c4c4433386ba0cca334c4ed093116be25c84608b4f229c2d345498a9228bc19545ab8cd216ac2d789651305169e25385a6898f131c0e384848a37038c28d4a7f991e0df242fc85f10421fea53ec657185929ee648837c946328c44bb49718436136a0ebc1d708c111a64b884688b6712942d94a799842305c4d78c291816158c25746d984261b642b487f294ef1a2c467472d91e208c4396436783da225c1f2433f867e0d9a34ac8970d2929d647387b10b7d241648289f094e72a642a38a9689a7129c25b84d294e31cd44af844494df257c1f24a698d960f6a533c2450a45299662189d294c731c4308444585421112315ccf51a0e347c317847f067e18ac1b34a3994723192530c03b0622031252fc3f9011a06c252eccf51a0e347c317847f06ba0ccc315c9b70c56346c52dcceb0c31296660589ae948f31fc6494843908612ba51ec8bb0011065658d8195163926be2a189d518421582232cd1908c926765a18b570a510f9e20083f307cd25464ce81b710f5137626e89ae838b2db45b781c512a1120e2418b1a857f0afc68c48d59a26235468a4a2d916e20e242ec8b110c11e8e15587a28cd7085c1e284d28893037406b844886c319ac1b0429185220d82337c66b0cdd110e148866e86bb110c1ae433f88860cfa33cc85d0cf1285e42e8c6a93a7217463443198632274a145c28b13a50cee5c8833a93a32c9c4e849bf942e23ba0bec86902f9255e3d888e69267255c473491581b62452331c01112650d4e1a68352893f28f447743978dfe127a187c397061d12a625488f281fb03f44df42ef80b20bba16ec05905b9123e2478a46887f23b42f384bd0cc610fa2bec57d11851ede54c8a97145a1eda52bc11d1499245e150830d0edd235e48b85bc918723b425f88d6840b324c6388c7c83e308140f847a18cca10622c7c7a10b1d05060a0813f042114a6461852891bb23741314a558ca619142314a5396ee1522528c2a10af5293e6388c7894830f143688a41042d226e08e81ac8a37239c072889a85b30a8416c432b8a360caa526c8570d261fca525c599132e164a2dfc8e7097e23d445e80450a5e106436885bf0b9e15e4524c69d03b525be078821289331ec424c411191ce076c4b781108ae71a8c2b94a47934e1a1c10945b38eba16ca522c48b0a6d246615086e889431af43d884a08f3318bc31587988f131e2426c8918948723d445e869f0fba1702520c69d0d22171251fc8ed117a12fc338857f0fd50a3e14789d092b325644e849d5988227520dfc8570b7216ec4d381be947b135c3328a16947713bc4a94a39982a287a51bc8eb1612061c190457b86120bf228ec22f00650a766498c29127e30fc1bf829d0a39119623f862b088615ec1ae84650665198633085bc946b060c03547c38b72098c4d387c292c7258c1094a338daa1c6410b4a318442261a517c55d16b1153e2a78528945b00142a34a2b82ce04743f94a298a32159a14ec9d5053a248a02dc05b0189289e4588d0a8a9f282c2a74a25981a23c4610856313bd288e4758b09030e13ea510caf511d223ac58481871421287e61484ae943b0f641e081ac942b16c450a41bf87f6213a09ec1bf0279286e01a816694332e3c19d49939a26264c68a4a178bb219242de430f882a0c3c2124a15876623aa509cb2513a1120e2418b1c893f127c2ed44af987e2752249c4af09250b5e16b86d09423148c2454a0f83360674108493b807a00ec2c845db8bb6216a24ec5e7093906be0d7893b036128362458b4c9417122c2a246e5986a30dc34286e5120526de2bd84648c1f26dc3074a09982e30a2503cc79140b30fc4ea8c64940730d41468c3690d721ac4ea4a018d2626824ffc397120127f64c48005070127ee08d83888ba32c6c58e8191043e17424e5cb4d139527e62d888ee93ef0cac5a68b8b13972d5c4828b61139527d663c892493e7225c44849f197160caa4f7c48b169a2d8248dca6b11ca239c540888908f5098613088f08cab1f2c32a4425839a1092130c2611236097a4f6c09504291e2e35188fb0ae71e2c1c3445988b215ca4f5cd13139e34523e4c1010f912786349885713c127a645387368aeb277c30844998f0e1af43c0412d8622215c45385750932127c4d3812c93cf084c377c4bb0ddd27963498857114e1fca2b3c5670642183c4f1c563181527862b687fc93bf158430746878d0e233a2d3c75d0b4d)))) (q (q (ReplayFast.packedGroup 6 0x217257cc5a511dd2bde3548a5c95e32324510425f83f2097a3eecb0906321fb45a8843311da2d344438a208a43319451884ae8253181c094852089a71dcc1e284d3042d1a1e3ee868695df1fb42ce895895db16944774ab9897e22f455c46c58fba1b144274aeb91ce12fc3d8866509da14ba574c5a511dd1f7e2ea87df031526a611489a895af0be40a9863a889f113c47a482f8fa62b5a3b5c8a70c461dac417823695cf1614001878490a710d446c422b872208aa239c1d3116e11ca115c22b10a52b5e44c853095870d441e8480399fe200c6804abf91e21e1c2c8443991da10e445b88fe90f321e410a4a8d8b4a2a6c474438798ca31fc34089310d462b0c1c34a6f9246298e5318c90945b22dc4a249f391ee29bc1f449458dea1f4c4f9483983da20e243ec1270a41137e47b843509bd1e9e0a187a68e672324399437990fa0de447448bf81d2039c53988e690d31f44476431986322c6c14588c515ea2bcc4a28b1c880f23d447688bf080d0e6e478886907350b6e472803d05b51e7e35d8a8c805300a447442b386221e7a096c12d11e50ac615982b093972b5c472485b9222216a266c4cd11e114a6294832a875723cc3ce83aa8f131bc43c4435f86be272a4d1c35f157d132e26588f2866b268c19a440b81ba102a34ac5e90d2916ae2d588e689331bc424c49e18e0a28b246bc0b711ad1f3e45389e08f4b1f3c1ac423f8f4a08fa0b4c14f02d11d6e3ad88ee818f031c4724295852a239a54dc22b1535173e1c885ce94c329844724445888a23da538ca7111ed16ce2d988f28b4f169c4794acb8b6223ba1f3c3e711ed1a1e379868688e723dc23983e28a6323dc2c4899f0a61223e44788f6955f08f4565446991da11a43034a8f82a62aba19ec33d11cd1e5e11d8796947b18c454746738ce628f2346c3490d19137637b84dc8ddf1bdc37747858f0a3212572c01d0032062a489c023003e062a42dc5bb04c616e412789128e2b21b438a46c783da22644e388ca808f09ec023827080af015c02e81ae8d6323b447286c511de1b1c39287770ef6244447780b711ce216c25c866507d616f218bc495062d13f635888e8880b101427e4add86fa323c648855b18ba1842490cadd11e5128625088f6913f08842c2474f913e228448147338e661d3a44dc38904f309e4490827a82eb05d447b42b183f60ac444d87f2925708f454d892a84471d843d6822295c71c34385826311dd2b86479808d056e25be3e98a02827304e44b7430386160c0c0c24785990e11c43c2498181d2039447a887113011396473846f09d6139256fc14311d12b760fb82b695b7098c4774177809605da0c4c189031a163256cc12504212b5e479830d01062b5406582bb00e6223256ac8f3061a020c15b420783ea081a014c6ad042a00a40bb46c991e60ff416586c8899b085c266845895a723cc1fc82a1056d19a6378866895172a2c47742bd83f60af2566cacd11ed2b4642c885711d200ec47847ed8fda2562567c8f70e0a2b361a389a511152b2e107827095930e244a8808b035d2b1e47687af0bb21b4a562cc7f0d0224c435186390666147c3178ac39a3a342c47d893f1423293c64a4a0383da0fe42c4476782a6133c49082788e9f2c1c47588e915e61604508474d8e9e280c3a647638ec61d9c48148cf880a22dc1f143598d12233a020c3590c2e0104560c55b18b907ce0f98206899318642644abf939627c255ec23303152aee6488922919b178c4664ab98f62103a03ac08b00ea06ba55bc5b111dd24de0e5893680db01b403a4193832601aa515c8ef0c82197c2de47eb82f2049c47686650fd523e647988f9057101d6479807511f228aa3f6c63f11d62c2458887ec956b2d2c4768b670e3928ae03a806d05710bee0a987b105f5272e464863f1622284c4e545e18bc214b244ac0ab0d591ee647686650f71201667f88051a01219e4748183006a28aa3cfc79f061a131a2a4cb83088514a627d854889632d64294444b91ca1e742254317896214b20c8c31710cd063e2d2814511d1062e58d8b1d032223a42c088eb031e062a250c5e90a69122e3c78705094108fe3298895047d0cae464863f1622284c291848b13962d0c5ab832a896b054c25a4ab3934e24541094a5b94b6346a40cc69b0f6d1e4e3e38792852f0a5c40c448f875e123a053c275014e09c2558c127082d2abe107827082e70c9c0b94aad8f6204c2555c8e5039629822b5c8590f9615aa53cc4770cf51cbe2f4872e86cb33fc1b28d0092a309fc14289508eb7199453c4131883204c20b4c16908d21d6a53cc5e70e211bf634b82f68ad715ac41384f889df1bf444f84ee92a306f44a84a03841e133a05ec4af14f2280c05e898903a12aa632f846689971f9c265887e94ef1f3c53b47398e7223c2398c8f10f3a1cc447849d7878a275c10b497591da1c94461433d867a25d4197434791ee17a41a3418b83160852553c04b04e92a9608181090429227647b85e31139281e4918a07191d2a8e34b82fc93cf01fc0d5498b82a623fa277c8d310461bf213ec2150712012c13e424d89de09322e3c127118507061d789e682e7049c2e38172837b07040de821489d3066c27447ed8fda117450946058be218144c588ec905b20b46894aa1813a09c203dc19d00f526a619482f8866b0cd41fd426784ce) (q (ReplayFast.packedGroup 6 0x13ee18c8b4300162d3c32d44f196ae23b4005865d0cb615745a18b4e8993169456f43d589f60f52191c8e508aa0c8c06440df81be239426b88e6898f08a452844b1811a0fe41ee44ab938e1b1c0b8821081bf037c47343dd8336232a1eaca850961037e1ee84ed095623c418884eb0b72139c10980df116602dc11483d5098e00043cb8211027e2c2c45644c78b4a23a21eec5b111d50f561ea83dd05ed12ae27584e70b72084c21a845e892b08c41ed442f81ce03843a940df81be23cc39788ec87831a6c57340df81be0f0410d80b7047a24443c840df91da1cbc10d842f09e2037c0068013055222cc21788ed0bd21c1441c81fb15a9037e06f8262885f0f0405b891687830f0426b88e687af292c47843c18782169447443c18fb60f041eb83d9116602dc21787db043623343858262885f02040e58a1d00fa04740e58081155623c442b842f11e6272c18687e489130234465412b8f2e0842087c10f0256180a243c4c9136d0a6608e808f0c020a6221cc8e712ca1e82218c8a71389102e3798488823f07ec349872c822f23dc37a88b7111d044e08b811f06a2044a06fc0df086a102a215c4bf0f621d221ffcc5d0c26298a1fac8ed0bb2199436a43ef9a26345441a838316362c7457286ff13d623a42e983e1830e23aa1e3c159098d0ee638788f6876f0fe420e834307dd0c2e4ea8c210ac10c06046807c844b2cec47941e991e62cec507417187ea24820b7c47f067d009e0b78301047a23bc01388f111da0f6438683e107be0f1c2f5881f02e228b4479417191da1ba416c88e7016e1994215402791ce05bc38688ef02de139c2f588a902e2239457c81eb170623243ee8a1907fe23b425c84ab18ba274c584831900162bbc5a8865b06c2195c33a867914422d344268d251082211c18083d907c20f7c1e38449092a23bc4768491047a23cc2288b57093e2d0c2a28c5d0cca23ac6108b8319361ee4339881f11b210ac30181e905fe1ba41858c0b182a30a405e8c6518fe1a04508893f06fe302c4bb881f0a1214042868c5d11de19946108997170614fc295802700b208941db843101f203ec2c987ef0bd90ede6438c71090e2abc1db83b3038a0ee20b8c16f09ce037406b830107b20f8411e84f302a612ec386843882df05bc47985eb145a23b20b7c84d11de0c041ec8841107a098c0b886bb02de23c448c88e702a6205c476442b91da12fc4c543018d7a23c43bb823d11de0c04476892d11d60f845a488e911de1af447883110f2e283c3e986950e890c0647286b1122223b447783d907c217ac180830909ba23ca180c8ed08560c0457f88e70a76199425c843c969316944774b4791ee1c345664b4591ca02045554b418b4a23ba3aac8bd0ea9208641085ec967f12fc3a5459985760ae40c881fb0b312cf6118841d071518b631688ec87ff30841ff489d91ee1bd444e41938072064a43bcc210cea19dc4f1847487ff195c616887682bb1ec435e87d90b720ffa0a8c15102b92cee18e8744929f253c4784a89916e2a222a9c8f100760e4418882310aa52ce62d888ee966f23ac583858116452cd655a8a18891b215c344848c88bf1aec3d2402b91e200bc015845f11c92c5658a88f4966706443b74aa991da11a43338aa8966308744d347338e66151222dc71b13350b5608e82d4889723c4472845b0c9a1cc422589a6804f19143298902804b009c012489f913e1e12587cb0f190913a61a584e8827b05fc08d813c92b30c3437e46758cea308461641eb950209144ac81eb13f22882597cb7b16ae2d92596c4dd091d067e47481cb131200d40cf45239192148a595c5eb0b792ca620a841b12012c4e0e98b12964f15f440648258d1e20943a04b2596862d2c5c188ed16ae2d844f889fd16ed1abe107844e833f23a45b68233033e1aba591cb11142516be47389650b5e084a4fbc3110df9165e5c18a1883d72e0c4fb41e783d607640f389028107020c2cb42f585ea054c31d88e6964323bc33285bc963f2d945bd4979905620c4481425790ae095a012c02504e11f7e11c89788dff175c3ef449d8dfe127258cc1d314650cae58488eb11d22bd419545898bd2162228bc8b50a2d2c5e0f689c7056d115e22b89031126224258ac6d1089d236e1cb85b912a5173635e8654858f047446d89a50fed06862e688f4812723d434e81a101260b1a12bcad10e3e095c47848d3939a234c3fd871f09f92c4e09388c28b1f194c2c74aad91ce199425f8aac927323b433284bf0f8d17362bc88f5104e1f2c2e642598216030a12bc25704b10ffe2dd880c83eb0ffc49c41f183ea07c244dc89b11e90b1664282c5190d2a9e1c483b3154e21e2580c389041209da52bc1b1036a07b452b49c3938623c24bcc23d04522c02054c8f3123a022c03680a891731c7c42c86ce84bf09fc12f42598e3e2b4412c474591e602341fc89208a7f239c29f87ad0a5d1d063fd89790fed00fe01f88e68cdb1d143a0852e801322e4336886f001120be41788f6961f1d8c643432b830e0caa44dc8710aed1b0e114889a88731b0c21c4b0d820a0224061417791d6060c0bb4b0b824e2c1647685e91185275e07480e501d622f44eb4b0388a6253a580c65511e12bfe4738153097e24ca57ec5b111d62a6c2d288e884570d0c1154afb98e2156c63c8c93191e217649f892306fe) (ReplayFast.packedGroup 6 0x28646108b1d11ce11b458489a314fa002c32d836110ee2a1c2358cff19d6317407080e31116308454089a314fa299464d8d251346130c4768b570c1a11ec6a9886b070d079e0b985dd11ea2394479830d054213b407885cd10de1f2c35e87150b720d643d88ad50d7220342ef878d0f0612ec1bd840d011e1ad424b81e70ec60af44d043458bb2235a17ac5dd11ea23cc15088e70f96215c1f44173868a13241d688ed0bb21a4c45385dd11ea239402c88bd02e61b2c07d80f5096e271411c865f069a0d3c1a88ac313421a5c47382f5100e230a32fc693151a215c30f85b90d0e03cc0e088e6896f1a4c4538787049a12dc1a6835910ae197a365c9e911e9197e36c80f30db512de2d288e9151a24ac42b8abe82e723b42ec84b70c4205ca306c5d90b72183224bc6dd0e5a118a1f4c8ed07ea176433283e8868b23b447988e50542239c33285d90472177447a84bf117a125c2ee88f511ca239c3d884ed00b20d1447384bf0cca1fba24bc91709e602dc0a9841910ae1f2c4128a32880b2034556434593a6239c3d884ed117a12fc33285d90f9616e42d286d7101a23a410d849702620e7c1a284050e6d187e07d89dc8bbb1b2c476429d982a19dc23b89ad0f4219ec63e829c829f0c4434988a710ae269c4a780ed075e0acc0a787ce8a2b1f4c2ee414f829e20c4415861f0d26229c2ec81690cbe199c28a84850e5a2aa2376c515129d1b2e36586ed0faa239c37782628d971b2c53888f28ddb23944db88a710ae1a4c0ac8a4d023a15a448588e911ce1e5c57282ad05560f4435981410dd92b9637786690d26229c42b89a701e2051413183af00020acc3b787210dda1a5a003c00704b926de3658a7111e523361f881788d9722dc3e988cd0e1a1c2c131451d828626da1cfc2430d950d2e472803b0cca1764390834b031e07541cf851d0d65265e4748af30baa265a324c64909ae239a324cae511da176432485bc93231a3c3fe46e180b2049c2e4817887d31b844128b1907d1252e1078b1488b311644c8894a96370c2c63248639622218a38cc8ed117a1c62202c2a1080a1c6235cc7cb16350d6635c870306b12c6e07886d6929703ec4a5445981f6116258bc63f08ba2832585c8ed093e239a26fc5b909bd2be611c836c95ef31745324af1895e19e2577c697122d2b96473866511d92b7e3c78ad58d7a1b1a4f0c89913c12abe53e87a0859b32141668c86928f30544a34a91941a2912306c8990c192a2e377848e94ef22044c345758aea185a4a3c759128d0e1e62e8386907b1f3441e46298c522bd429342458daa09145888af50c522c220b1c58102c5298e37a889082c72c1c4758a8111ca29ac444852502c5228e4518cf28f43299443a87a090372d0c45945918f46296222ac08d103503364728455019a0c8c01e859094a3269c4a74a4b85da326a510c5410216239250ec183009601aa50bc69516862ad23a9cc150ea527c647b8a0f14e11b5e109880d0d3e1b5a0c8c19105f1279e60b854293bb03d42c649d58cca23ba4afc8b11a162bda1b5c8f506d6257c1b7425f84be23c24e9c8e70f6213b44e8c66512cd27162d2879711d1025e04b89e69093277c3b48a3082c7283458e8b1b11ce2a040b188488d9f23a40a183910d9d20ce68988331a2926de1c88b3c92ef23dc21a8acc911725dc2b188f08cc323dc385888a8c8b24b433a430389ae191433042c391e6061418182c30575231e05988c69333149c59b8af4932f299c5054581960e16024a3c7a1125b3084614492184ee25541394849941a212431f423788ce08da0b9c60302e61812024c6ad042a01240b045278a4e284c4e889470a4523462d888ee87d307b444c83e89193085c36889dc918b169447748b3948a1f743a448a392462b9c647488f91ce2a04444852490c7284c22e871c90c322c44304847941611742a2483d912e1bd446845a991e6229c2d448398b4623ba2aac555153d205e50c88768fdf03c423047ed8a46282a3eecb5714151e9e5b08a9080b7017402d471d848a284c4e8894714cd160636a8b1113a22cdc57a8a66895312a447943e18c7e283457a858107c22bca254c693114e2664254470f8cb21c3a22bc00b0a6e196c34a871c80671f3422b402b806600aa19cc6d506711e8662289d28cf3311450b4675988a19e232bc6570ce91d6632b8c2e88eb11d433a475388ea30ba19dcb7906751d265bc89f086330c645a7428b85162d3a29bc28b16a1002e145800a86f30de429b454586f2151231fc3791699149e46485268b33232431f4245848a149a014c02911d504b6186812c8a5323e42cc443182a62cfa1afc35f0a510d1626d8344829710c447941138296044a397c897162d1cb64518862891b123447846518972179c32846878d761a1a0b4c16911d91bce3798a768d8f1ec440687808bdb169456585ec89031d6434c84808a2f1ae438187a489e32e0c584831911da2d5c27888c905221fb428b45ed96120c6414785ed17060a4450c8af10d8d1c3e32d870e8e3b2864148470f966a0a4228bc51714311b56122863e8d8f2d445a684328d630d0c3d3459b9706110c2cd85ed11922bba2cdc8ef05160c644628b090b362bd234ac8ed16ae157458f45ed80162d4432d451796a22d9438e434591ee0d341a2851711e9174e16082f88ac323bc286c6651515))) (q (ReplayFast.packedGroup 6 0x6c4c3416d80ee03ea0a7c07701f723dc2f1882e81f326140c540f7981629642a1867881db23cc0cd82a903d101de03b837a811323cc0c283f10d5a022416582ba80ef03ec47688e70cca01dc07b85eb11ca03b44798917016e12fc4bf40ed91da239c332807707ea03e447885b901ee17ac00482bd0dde22f425f8a8b0e3229044d38a330ed61b4c07686df0c3a1bb207dc8ed11ce199403b80f911e2215c3e580f70bd613b441287b1117a0e1c51940f991ca23b4473866500ee0fd43e580f70bd603e447980fb11ca03dc03b88e701f223cc47689d305e903ee48b8919016e0d140a98009117a12fc320864b070e14bc16b8a330da61a74311874b0ec2069c07d411589da2c8207dc8a50e8103e6476866507ea16e43e585eb114e03e408a88ec81f303e415e84bf0e32215c34386d3119225942fa8b2080ef03dc472807711da03ec4798917068a239c25f866511ea17ac07885b9024a05b207dc8ed11ce03dc25f824d0cca23d42f586ef0a2a03ec1a2816d05d903ee47380770dde0934478869311da157447281870b32245c177876f166603ec4788693114e07ac19a890a81f703ec19b852714262bd45888335161216b40a740fb81ee01dc12688f10d26239448b82ef1666215c07a80fb18b623b428a8d530ab6239c25f8c0b0cca16640058b570aba197447a83b31842326c68085eb182a251c1a58c29068608e46388ceb09e631f4649893f0a9223ec23a8d0b08ee347433e89310d5206cc26a8d191a0e33cc4918c8f18f23194257826706590d2e03b82ef1666239c12686ef11e21a4c453834b15ea15bc19a8a4c8697349417788e500ee245c62d80f711da14546a9855b11ce093460586650b32002c5ab855d0cba1e5c6108c9b11ea17ac2938537165e19bc0ce89490d66207c63889390ebe222c14e43378a6e2cbc2cb40fb914e1f9c43f83c5130503d607d80f50b250cb6313877308d20ef43b842ef81ee23943cb82ab141d0bb6478869310ae03c42dc826307f60ebc4d389150b4e187c16dc699042e0a1e0b487ce849b239447a88e70f2e03dc07881e70b7207040008a0e82db0a840b685fb077905b614986fb069227c2092c899086a2a4a03bc8ed01ee17ac4f088e7097e1ec403b812509da239433288f300b203c42dc880d073e23fc0e983ec80ef349403b8c0b01ee239c27685a503d630546108c2911ea0ecc0928c5d0b32002c57a85270a6e196c2ae8b2f0cde165c23a8477128e17ac472866503aa063c47886bd11e6340402c80f10b8616e43bf87b1097e2784363880d1aa60c343c189d315d60b7423e833718e223fc63e88bb115e1a04675824d0f0a27ac649835b0ae623ec1be8c8f18f231942578685130e05b41a28624849b19942f588e50306042c37084690d6a18842af4247927e354c3c5407791da049407b805911e6239447384ed00760c742f5866503aa063c47a82a7076603c42e185b90f6212fc406834b0f2e23fc575839303a605cc03b889502f105ce58688e4824b049447681730faa0934131417391ea239401d80f70bd6239c276866503aa0c443cb805b02e61acc1cb83b303a6216c131800115b21a820b9c9d307d10496478866911e21af442b8abf01da1e1c39c82ef08fa0cb42d282da81ef049407b88ec824b169447440f791ca03dc0b9812511ce091c07cc8bd097e19942dc85d9001223c4114803b0f960c441fa86d30c3a0a1c07d80f908d60bb40e0869f08162b5c233864b06890a1e38c88a711e228cc520869107320a1a123c3a9048e23b21d4c5a511d1091e092805901ee23d40b988f111ca239c453851509d223d411484bf0cca17641d9879700760c441e88a6905fe1bf405b83450e42054c331820b039e191c1f181fb04ee2c4c1de824706de20dc4e684fc86f7169447442ed90da2144410411585da236c37940f791da045407b8aea822b0dec08a88e685db0e5c1314115824a1bbc08a82e19222237208ac8ed11ea04940b988f107d2176447284ed0cca07540c788e500760c443cb8229022a239435987211689045646783d105c20bb408a83a887d312fc33285d90f621bc43c943a983322a9a1bdc5a511d10496092837b11e623940b988f11232245c0a980b711da0e1e4e888e686f7049447689d286b3244c3db4125824a1694474412591ce04941fa86d111da19942ec83590f9623940b988f1007623cc45e84bf14661b4c34e8919122e054c1a2874b039e17e40d388d286b30494479817311e2239c17ac8ed117a16e42ec87cb11ca00ec1fa85a50f6224e43688217000a1a7417a871f01e21d0440681a70ea9049609288e683cf23cc15088e5063a13a4046874511ca1a5c555413f87520d0c28e412591ea23cc0b988f1054e23940f38919122e08a415089f702a60c9419480b70e4203c447a82a10766049410e805911da176433284bf164211cc32388ff118623a421a85c9027e23344f942f591d213b4472831d0bb219940c781d50b2a1ab404480c3020a2baa0f3c0f102e6016447a88f311e2239427682a7063a23b42ec85a50cca23a40ea879700760d2c1c98473043a24e4202417382e6177447a81e6857b11ac54541e7914e1f2c526856901e22a2c47341738bba05cc17a82bd03ce239a15ec0e101c6222c47a8b8314da166407c85a515ea149c29b80f715322a041ab8b170866) (q (ReplayFast.packedGroup 6 0x1b4410b81e303c21a742e281fb04ae1fe2044cc5d0b320cbc0c380cb11ce28fc5848b11142614dc34a812d01f623cc0868b83143213c44768aed15ea148c50689050cae11dc2dd860d1aa6106c20a85d9097e22f446182a1061a130c6928c9b01122a0464d8c5d14da166419781870196239c51f8b091622284c29b8695025a2e0c50c84f111da2bb457a8523141a241432b84770b7618346a985d9097e199436988bd12720fd444588c316ae1f2c69288570caa30844008aaf029e0cbc26288f2829f302c60a82ef18ca31fc5088681127e0dfc430892307fe277c23d8a730d1e17fc2fe87fc811323c4606803b0452131c60a894719d6097c19280890f4631945628cff076620442db85cf03ce1faa0a5c69f0ea9043609680cb024a23b425f8665001203ec03b810d01f601dc47682a1061a245c17d83a8824b1f2c428886d109d043647680b7068a192c0eb40cb819623b424f88e6819704940b488f10d26215c45388ed0bb2239c3778665019616ec1fd8287021a269c2b48a4c821b16e41d782b28197239c0b488f1024a1bbc45385bb07f6032c4d385691499032e07d810d11da05a447888e7065e04942ec86650dde16ec1fd828712b619a425f816d10ae1e5c47a8263072e000434c84e90d2e2a8c10881530d6e020401e80cb0ea2151c3bc84d2821b23b4473866502d223c409286690dde05b4197879701f6053c236810d02da03ec0b488f1024a239c33488ed0cca053c197879711ea02dc16084f309d20f42086c2f7033223b425f866511e219a437785d910ae03ec17c82f70296174c0a986f907a213ac1bd821d03820fec08682db1565066659883d082db04b409288ed0a2a354c5368599001615745ab865d0bb205a44788857181623d41d9832f0ab6061c07d8d25047a25540a285a50b7216c42dd8af516120a3c1d785230a6e283434a83990cde11d447386ef0cd219940e083fb1566326c6108699050e083c4d68a731706241460a86451852066401e875102da09945408c3508f612bc07b89df0cfa319c63f8afa8333229c11e88f110ae1a4c14382b311ea13a437587c082db1dfc13989c9052d05a647688e702d21ec40b682f3029e0ea20b6c8ed11ce0cbc0b484ed03aa19940a284bf0aaa1ec4114803b062223d41d9819908c205b41728b390efe2a9a0b4c8e7024a1bbc114832f062223d407d824512b605a41718263000213a45514169825a03ec1228b830b3223b44738aed07e214dc34a8a19024a1bbc2dd83fb15ea256c5408c9b0cca14546a985d916ae08a42b185ed0622156c453832f030e349417e8c7102a616e42d88263075e2c243458481184221dc2918a0d120a29f4543867b052a29cc2b681690fe90a566388a6d08f6305c435833518fa13141f44245825a03ec5408c9b11da239c33281250dde14546a985d904520cbc01d85630bda16642ad88a7030e34940a7846d18b631c461082f1016e0d145c182450b760a544688a2b0b4a0754325826314260fec3d68b0915ea1a2c29b85230d2a283450c890511a60a7424b8c0d08d22792178c22901f60cbc3cb88f509d20f6a135c0550452096a0c7c4770cf9049609288ed0a1a239a092c8ed1672239c332812509da12fc2aa818f065e07543d888f5076623cc186877f07522bac0b682f105ca0bcc0538392824b049447641e784d6096a092c8e701f6143447a832f03ce3174473812d15da0d2c54086d51706115c29b8695143221dc23b8b570a1a29b457a85bb1842326c680832f030e34942d88b090a4628344828aaf080a302c60a8c290b7204946a983bd08f62a6454b8881117e28844c98a31095e31946758ac483cf079c478440581f6239c197850d03ce23d21f8caf50a4d0dee47384bf06790cbe2d288e8825b04b420e80fa825b23b42ec847d114e1694474811f11ce199411c84b706f623c442b84050dde19a423384a9029e04b4476847d096e0dec47888e7047219a423384a9029e176445385a511d2047c3328857080a02dc234884b0fe504b609689e50ad2052c4d388f10952053c473866911da199425f88a70bb204b44f2856908d213ac4b283af0bde0acc34c82f9042e054c086832e82971d7425385a702961be4599412d8cca1f543eb89650582174c4da812c86f7239c239837b07e112de47b88b71139125e47681690cce25e223ec8ed11e6239c33284670f6213b41d489bf029d11ce4e28239151a0d3c432446d861a0a843c882ff016e0b02234c8f311da239c25f82c109e61be459085f50c02180c4ca85a888cf03ec186866504720a843c882ff016e14340a782c0821b04343ca8750880b15b40b487f080ef192403b43bd98ba30844358c6518fe2844340885d07fe277c0d383bd18e231e21f8c7b107510fa64798c5b18ca2bea1dec3ff191e277c0d9889e8753239c2768294873f08a42bd439991da2d5c2ae87a6872f16e41d787c287271c4c312821486fb097408088d486f72c2c0a741d58bb219940ea434b8c520a3a19bcb570a9d03e62ea85d701f10cd6496867885df2d5c4768a5905de28c4421432d905a20cc48142f592ca2c82177c88108f50bb61c48a1d04290b5e33285ae83af2b1c0eb852a859706cc4ef42bd91ca0c440fb839284cf185c52e424d96de18b45b641e9804600844c341b381c2038c44540eb81d203ac44541a78032) (ReplayFast.packedGroup 6 0x16e42dd8c65086a31e4019825719d621b449f85bf089e0c4c39d8c868a4323944738889150230846058a6b0952125c63286130c22095c53d8abb00820dfc4af44a9981630546148b4314d612a447244cd847e1e3c35e85cd0e0a049443787810f5200ca18bc8ef11ce239447a80df0cca23c425383ad097e14fc00485e9047220f447982a1116a1f2c42b87b9164221344228a5515c61e942df8263089e262c18b869d0ae20c7c266451f8c5a1f82189c8f5098633fc4dd8d1d0cfa249449882950a3d06565a18901038a06542a7414b829623aa0b7c51d02dd091e1898ac1048d0c4e60588f1128e0c4c12341c991e223cc3ce869310ae1d1c2d083c50392238c27b44d191e21e743ea87d70426269c581409391ea22f43e588f30f3a1a4c47380930b82076c10b866d0b65052e0c1804b02f1039607280f50221038e07180e502960442228c23908a2134457c411591ca239c4448a8114d62d2c044811488cf2bd40488b4308ce0caa28fc799094b33cc28e441f883e23ba230c9bb19e6347428e834485f7129427b42bf927e19f41bf86a305f503de47a84c319fe164407b8245048e24c42ad82bf18ba118228ec8f519fe130c40a451989ae2c8228ac5a511dd14365358a810926211a0f9c1f3042113c62f9870d0a69137e54488ec874b006400d8aa6873f0e941cf4483982a121c05e8482878323b434383c11659089e105822704ed0a5e5808214847723cc10a8209014e248411e823b0f820a5c05883a5010a14a20b2c8870d5605140b240f996862bcc2938b4b11d2032c1ab80f889331c3422440f992e608cc5a188b312e621a407c43c18e4a15f2164c4d90931062e2dd84de8083302c4788c211686185c6428c8708e20b243b4818b14620f0402044979502308448d8496817b30843a487e90179134e5a18a4508e512ee145800a8957016405344a9935e12bc25584a9133912ae6058c15185212aa15cc1fb011e1ca415c44b78bd6230a255ca59095e29dc1ea4497968629ac47289df092e03ac110869b145112a611080eb0a31129e2d888ea892f2d0c4ef81e9034e261c4c48496893729943d081e9034e26244b9447d94d623944738a8108f9125e4408320892729ac44788e4890f2a1c322856310e50e6630d8926857f23d467f8398853b24941cb8cf3068a341c15f829d034e15d2241c335048d093e127849288e71f7419d446d88da11ca1d5c3c5075511ce583847311d508de24d823689030afc1a2447d91120c8223dcceb04c911ce48d848303a111b643481d0872f3474261839688d309cc35384c31a010b2e165889e85b308c416c43c1849a0f02233cb5716c223b44b98a2f116511962cc899888c3319449f8c7903cd11660eb833285eb09cc67981d5050e0bd2181c9bb1a4a0c0a22bc327153d1156353862a880b26ec68e862f0cfa24944988cf3052a341c23243ff8f62259a0b7c4d5090e05ba1b1c3630a4d0fd6692862e87e31c0c55c43e98aca2812189cc8508e20c4a1a2c4d506890afe4f5889f057d0f6e67587e2877b207c47f434583820d12178cceb05e10e664dd84c307310bee0ea892505f50bbe177819884cf1a9c13342f198e2340463c8257127e26ec353839705e10b2e16586108763302c4788a5918ca31e412b893f06fe1a8c0ea833f033218bc68e8a27124a2aec6438471109218421ccc6a306050bee51382fa872f340447a8d1d1a3e344c68a87e71a0e0e144514393902625821bcc3b30efd0d8e22e8b228697066419942f183aa0bc21a2c199067d0ce651d863312a50cbe63c81b31409022638e845d01110c4e4a38c15048a30a449886a303aa0cfc0cc862f1a3a26ec49f87ab03ce321c63c87690a41091e33d87ab1262091a181c1d505f73474178c2f1067d0bbe177862e85eb347419982f18c5e0662177cd1d04cb33cc132428986ee324414442db991e0d8a159c31313b50a7630c8d1a852b22c4352428791623432139c8fb0d49099647d8d0c84af31fc64a424598fa19fa0f3cc7d1929078e32c865c8017002c32d41e18cb2196a0eccd510c71075e6a8851e83ab354c31c41c19aa618f20cccd530a3d05b6047852c82d307b444b84aa82c7136456f4049809223a20a7c013118d02a603180690151052e22c88f0825b1154479411582c6239a089c30311dd04360cd811281f716c447740cb86f20246293863e80ef01dc473849f11d9022619c8a1280ef032c3e588ed0bb222f42dc8089114e239c37780090cca12fc36986230c3a024411e88db134e23c403b80b7068a192c2fa83b114660e1c3d688a5123d024606586ef0de6098a03bc311019616e407d807712b60bf42dd815303821a7c31d40778cca01dc56b85d30d3e2592044c0cb11da16e42ec832f11e6239c33284bf0da6022408684ed0d7a1dec4a981d511e2176c01d85f711ae0242086c0cb11ce23b42ec84bf0cca043405b897e821b0cbc06588e701f623cc1508089047a23b42ec84bf0cca1b4c45e893907ea0c3417e8153021a1314478410d8b7217643e588570d760bd421c85f90bea1b444c88216811323b42ec88e7097e032c33286d3117a24e41fa812d001223cc18685b90f96049404488ed0b76176425f86650da600243d884ed022a1b1c593864b0bee17843d7826303b2052a044c089016e0d1432585f90bea1ebc3d684190a5e))))) (q (q (q (ReplayFast.packedGroup 6 0x135c61084bf111210746928a81092e14fc309832d04ae24fc1bf8ceb02df166425d84430516149c55a8a1908ea2d2c29188b3182a1d643228b5711da00fc1398c85190e2c3c0ea876504d231c4342811586660d7414482ee81631374131408598e2091201fc67d124a24c417a403391e61bd4478879d0d26225c24289290fa6215c47380330d761b04220873d0e7e05644c681db01ea0cf2019c8f30dea23c43ce8693112e1f4c42b83c68057239c25f86650d12098c10d84990f820ae41f580b10ecd009601f88e511e223cc4778033083e23b40428115055e0aac15684dd10ae060427483b307a205043e0821900a205bc01582df004a083c2dc8ab2830323bc2d888ea82df23c447984dd0d76098a08ac8f311da137426888e7097e199426b88f10f3a1a4c42b89f302de07b435d86c1134e04545008a4d02b204d407283c50756085c4ba84f703521d0c27f852e82df23c4479869310ae27cc0f6815903922802042c8f30bd228b201fc03314e2239447780fb11d623b42f4841f11ce19940a284d709d223c450a83f910ae22dc25f84df10fa052c01f823d0f82086c0428263035e1a240c08a3c807f107c47288ef006629c40b780fb11d623b42f488e70cca05144788a15116e12fc43e814b09be105c3dc84d70fa60a8442b8203083e2394477803314e205bc07d88eb11da17a44738665028a23c450a88b7097e21f40a584df145a16944448a6b15020cac26b86ab09d22c2469283f90d7631c411d8c0b0b322d0c25d828b06c62ad43378b4b030e124c2698475184226b460a864511da17a45168c5d128e091447886bb11ce23942458c9b0cca12fc45b85a515ea135c5ab8b8315b62c84290870d09320d944c58501007e09c211dc3691642098c10d870d093205b4359898b0a1206bc03e8051038608ea101c84f0b7220442dd8853086a0c14449898b0b0e162c18f81130776108407182dd147a207431a41bb85ae239a0c0c61f0a7614aa01fc059007d05be477803311e2107c472834305420edc200840314e20fe41d380fb11d6050c4e081d311da17a447388c309162c4c332893909be1aac228814b030206ec3708203035e044408d808b0a950456479875d05f500ce01988ec81ef29fc1658a7a812723d42618cff19d623c447288e70916326c638824512621a8c4448a8118162d0c5358c6518f2095c49f89bb1a3a169457a847d0c222aec0208cf302dd00ce5c188f5098633fc07b88f30ab623c4477803311ce19a4472866509ae31c462d8c0b1686107c08a8a6b0b320a2c219823f15ea26c4253818709a62a0444482bf11ea1f2c44d851b01250afe19589470f5612ec337847508ee19ec64d893f06fe1a8c5118c21135a032c6758316848f23c418986c1078103de5c1803301ee302c2cc8b4309760a2c20f8115086619bc47288ef11ce114c0c388f50fbe21c4584849309a611d44788239184226b440d848719fe130c6388d25047a0afc64d8c15148a22245ab850d017a0cd46758246862723c442b844a857f135c3c785b9034316ec36340f788c6326c47a88ef11e211846108d25083e239401988e708a6061c22281d30542302c2cc8b4309760a2c08a84330cde135c44487cb10ae130c67f85b11612124c2698475135a31c40d088ef11e21b0435d872518e2302c2308c211686107c08a8a6b0b320a2c21988e50066239c22981870b622c2424984d3135a12ec337847508c6326c692866509ae22245408b830b7a206c3268c15090e2bd45118a8519d603da0d0c84f076a06846058599168612ec145841f022a10cc33788e511de00cc4738453030e118447a85b11612124c2698475184226b4231866509ae01645c1804b007e14ec44f8c71193634942618cff16ae33ac22741a196ae14340d08153070e2e0c40d8487094a0ec20d0cc0b184216645a1828b0866124c26989ad097619bc23a8a451936239c33288e509ae23d42618cff11e20c7c13880e31706083c40d80bd0342305424383350b0a1eac15f8c7918ca319c62e8313092d0ec65a18a451842302c40d80bd09363054632824518f2095c15f83b11909118e47788f111ca239c26b878f0d7a16e42dd86c688c3239447788e711e2215c47a884d094a239447788e709ae1994019841f0542114c231884d08f211140e98c71184233ac0c38c0b0b322d0c25d828b022a10cc337888911ea1f2c5ab8b6108c223d42da857f0905118658484930a1a134c23a89ad08ee11840a988450b7d11866108c9b11ea130c67f8c0b11e20c7c4d98b8301c6083c24d80bd0342091463285851262291c63c86a3127e249423044a58896317218bcc2111ea130c67f849b017a1eac18b4483948625d223cc3f90542239c2298463097e11140e9866509ae23d43e5805900960144160803f103a253423c853b00ae28f430185f10c121a744228b1488c7239c47a866509ae1f2c4228a7488a716c4475444f96c22d0c40d8a0b0905112e4e1845307810ec61d88585049a074218bc93f18ca26ec63c8d1d124a12941a2431395ea08fe2cf844a806723d43e588ef083e302c4788a6b0b322d0c25d828b11ca08fc06f85e9107a317418b8d250b6230844758b09030e0d8c5a58ab50cde31c44738a810926222433285a50916002425f832b09a62bd464d853f182a251c23a89ad0c8a2e0c48784a908c6) (q (ReplayFast.packedGroup 6 0x110c23a8b5716962d842f588e511ce222425b89390a1a049c0028749017a30542438335012623b44e085eb0c9a2c82049c8e915ea061c0a1814b092e262447a84c319fe33ac64d8c67039224fc4dd8d1d010a24c435188e7047610745ab8b8311de23941238c5d022a33cc28e80930689038e2cc8b430976302c5c1844311d62c241b1828b156a165c23a8b5716962d8464d88ef184226b42d288e915ea07ac0c38523182a121c6758a0b185202f433c80e511e208ec20e88e5004a17ac47788ed11d609042d288e910ae1ac40a18343075a252415089c1103e239c33284bf096e2c8449c884d10fa180c0e78005029626f40718c5d1386140c57f852b05fe1b8415a81570355038e64d8c0b11d629ac2cc8b0906c608ec5a1828b156a165c47288ef184226b45c18b5716962d8447685a511d2061c57a8523141602f40f58c15185219e420e849718ce072449f88e7111233ac25d844308ea121c04289311502184c08a8cf3050e11a41cb815d047623ac47280250bd623bc47682410b4a23a46758c9b16ae302c5848b83030e2bd420e8497168629ac2cc836316962d842918a0b017a319c309811505162ad42cb8c21135a07ac60a8c290cf2072449f8cf3050e0e5c25d844308ea121c042893108d2050c1d6894906860a8440f88e7097e199443e814b127200144c489c11642194c29f88f1109a044c4448a810fa621142dc85bb030219cc429898b065a224c18f86e501c60ddc2c286170c36346426a847f067e31c4159415d868a31c4020839881cb23cc62d855b18ca19f45238931127e23cc2ad88e511e21e74477815d18b6215c6758c21047610745ab88ed1706326c60588e7092e246c26b8665109a091c30980e501c634044dd86a718e20a7211dc8f711da23bc566870b168e098a0acc8f702b214d20d9c9eb132606cc119860e804b009447b88ef11da1f4c3308b4704c50016473866509ae00140ed811115fe12aa104ca5111e106a65a3866104c5045e47b8897022d05664d2853281cb23c4479879d0dea225c349848502b203941e240418c220102019c03313bd0606476870b150610d201fc92515820452019c1e90ba10096473802511da127c472402b924a289c35381d5066606643178ceb072d0096638802b004a239a015c8ef0b6223aa012c1a90056316c2cc8b430976302c47988f11706110c1458b0906c62ad450c847508ee2d2c20f88e5030e30844d68493148a22cc24d80250d7606044764025805623cc2ad87ab11ca23c401282c9193624fc5408c21083a23bc2dd8d2517061e7462d87310e8e16e457a83af0952132c6328c79006633ac01f41a98b6223ba0c0c0b111dd057647984d109ba23b2015c8e700561f4c47688ef11ca1f543eb84e10b4a2bd447885b10b7620fc131872502c619cc0898b210ca6326c4758180822b184c537402b9816009420e88ef11e200ac47a8c21170616645a1828b0b6223ac5848363156a28644d684bb088611d45a5841f030e33fc69288e511da2d5c5b081150bd2231406f883d15ea243c62e8523099a11dc24d8a0b193602f463288e7039224fc47688ef0bd2037c47884c307f212fc35587b90afa16ec21a845f04c605b403e8ceb15ce10146388c78822b239c5a1802511e21074477802b11ea16c4475859916120d8c5a58b5716c2302c6108b8305162ad450c89ad0976110c23a841f030e130c67f8d2511ca057412385a51936317457a84770936148c0428a0b017a31940e4893f06fe1a8c0ea8333033218bc68e8ceb137500ae0d488eb11ce23b447781150bd206a45ab866509be009447788e50b7616e421a841f0bd219940a283b3097e22dc43e814b0b4a2bd4478848b1936135c59086ab145a31742748187161210746928b8312b60fe442b853f0406002422f8a5504c605b40d781ad137a0b1c104802a840716645a184bb1816110c1458363156a286423a84771696148c4598947010a34046388520822b045447341a98b6223ba08ac8ef0b62009447288f111de215c20e81a90b7616e40b18c9b083e213c5358599168612ec6058b8308860a2c47685a515ea149c55a8a1908ea2d2c0c38b090a4622cc60a87590c8a2d5c5058b611112349461080bd066a021408a8c5d0f3a0f043a384dd075e340413187c30d320e04540849718ce072449f837f19d6080a08ac0251706239447785a515ea107c0c38b091112107469281148407302c47889bb08d2075419981990c5e34741cb8d131a2a1f9c30a87bb0ac907265278256822b2d5c5a18a6b0a4e2d2c5b08c0b0a46282c05e8c6511da2a0424b861319d6302c2938b4b0a4622cc60a859905162ad450c875916ae2d8450580bd066a319412b84bb088611d43228085127e0dfc61088ed11e204546898d150fce20d43dd8803070615941ae8ae713760ddc4928266822b302c2938b4b0a4622cc60a859905162ad450c875916ae2d8450580bd066a319412b84bb088611d43228085127e0dfc61088ed11e200fc1398c85190e11c40ea87690eca09a45188c71022906a647288ed11de135c2d28af50cca23c435e86bb0d82326c39282631082044c2de86730ca606065ab8b4314d6149c5a58b61181600945c1841f030e2c242918a0b017a239447688ef09ba317463285990976110c1458ab5143211d44598c150eb2191419a80850cca) (ReplayFast.packedGroup 6 0x1c3c2b18d0111d22bd40e68357048e195c0c98c2114fa0acc0728a8114d62394473888906ae06a40e88005008103965048af10f5624fc1bf86a303aa0cfc0cc82c919d626ea048c8e711de2bac47784d714e227c42f582191642141428085b906721b1a002c0f7004a0c3c002400b847e2394473800b09ae23ba005c8e500d6039401288e711e60bc46388c9b0ce2146c535859911122a04044853715ea02441ab8c210ab6316c2b1800b1a022e0c2b08a19048e0d8443b8aaf14f21eac138893f06fe0c0c35181d5067e06641648ceb13750c0e012822911ca239c4448a8111ea29ac1f7887f13d6267425a83a5160d0bc647388e5062e23ca162c93105890b363518302858b1a8c1784271857e29943d5893f06fe28245028c79124a289c35381d506360cfa072c0e50a2a23a2072cb09092629ac47288e711122a0404485990a6e23ac0c3827111e60b142ad8c9b18b600942b1800b1a022e0c24f8a1901ca08fc1b0865715ea0c4c15f8a65031e31c43d5893f06fe0c7c4928c79140a308450442c591ca23cc18b88e680d701ac20e80f683270b14166889f050a064a16dc931127e0c2a035c8ef0b6201aa13ac5b111dd080e172855504e901ae0358c5d01ee106c20a8025045231c45c18a6b0b32239447388891502022429b849f16862ad450c870f11de135c11f8af506ae091c32b88e90cca158c68088f511d62c241898187057e299415a8c21000a282450281c918f2080c3088b570acd058e2dd85b902c5080e53d837f063e2aec16d8c9b05ca080c1d2889e80d70c8401285630ab631c45c18a6b0b32239447388891502022429b80f7093e2d0c55a8a190e1e23bc11f8af506ae091c32b8c2114fa0acc18b8c9b083610544748d0111d62c24189818714122bc43d5893f06fe0c7c4928c7904ae00145ab8566800b23d41d980250452239c4728b6d049a1a6c1198951000a2a9c10a86ad15fe012c01c854100d50cd64dd82c8862723ac5848312864316c4477431f944e1a9c0ea8333063706641ed82d6862f23bc26e85b90f110bbe3d581d5127e0bbc1994313830e2672185c9bb04e60c160e082c906950bee2d288ee85eb1eac178c1d5127e0cfc177c9bb05370b240cc41f586be0f5460b829a839b0c6c0e681f4829f00340a742df8b320d8c23242dd8b021b5443142d79a3e0fd2165cd1f09a9070668e81c0859334741fa42bf982e1d620eacd2503a9076669281d8848b2a1c12242b98cea091215ac47704890ace543867a851319d433d42878cea19f2048c091086509c6506843284d30c2c33c42678616319a12bc4af18cd00ce0198a368343098c477402b834200aa123c46711d108fe2d288ee847713c447b422b86f223aa101c3ff11cd06a64238732834302241f0418181122c2429283e111d6291422e80ca82f7224c4558890828f051c115416f9a3a12020aecd0119ea341c68f8a5b0689055e1a18a8c82431bd43e9889711b104561d784e112c503de47b87d311de06a4476403380660c82072cb4311d629ac2cc8b0906c62d2c54084930055038e02c8a8e817b23ac1d9877f08ae05ea044c08908c9024e3678214804f23ac5848026810b31c407b402591ca0094476856111cd01062368a6b11ca239c54088890a8900ae40d818701f1009e0c387ec804b2394477802509c623c43c786bd11ce16e40d0402593f223bc472802511ea009c479824711cd009e477802511ea33fc47288e7048e317402040258b322d0c25d8c0b1706110c4758b0906c6009411d828b156a165c23a802718b611dc479855b184226b45ab8b4b16c2126c33e88e5012623bc69288ed193617ac473888909ae2c84123850d0c9a340405e88e915ea31940c38a47092e24fc309837f124a289c04283d9005502162ad84550c2e31c43084027804a08ec01383d9181623ac535859916120d8c5a1828b156a165c61089ad0126349425d8b83088611d45ab8b4b16c223b464d88ef0bd623944738a811112135c0898b210a1a16943298749017a23a457a8c15090e0cd40c38085092e319c0e4893f06fe038c68084c3048e002462e861319d605ba071cc0b11d616645848363004a08ec5a1828b156a165c61089ad16ae2d2c5b08b8311ca239c444850d0e92305405e833511da009c04988ef0b4a2bd44748187092e319c0e484bb088611d42438085193624fc1bf83d91a4a010462e855b005631c463c4041981623ac2cc8b0906c62d0c1458ab50b2e30844d68b5716962d845c188e511ce22242868749182a02f419a88ed012623bc2d28af511d2061c25d844308ea121c0428c9b1a4a31c4290402791de009447289c1181623ac535859916120d8c5a1828b156a165c61089ad0126349425d8b83088611d45ab8b4b16c223b464d85eb11ce2a044448b210a1a19343a480bd11d22bd460a8487066a061c042849718ce072449f837f0082009411d88ed11ce23bc33280931a4a2c244758b571706326c2f588f1116e009c0908417128a204462e82028083010462e855b048e34040158c7118f101060e48085127e0dfc08a80e309860a540ea833f033218bc68e828719ea31c402040e38392021449f837f05e1024e071809311e623d447788e5048e239a049cc0b11d616645848363004a08ec5a1828b156a165c477824101c630844d688ed11ea22f41d684bb1706))) (q (ReplayFast.packedGroup 6 0x256532812480172bc400580950325044e08988f482df27ac0b7416398b6251c3f48c5b11e61eac0f3832f09810506533806e824b002c50281c9032503ee2ad8a4681232a045798a67132e0242065c44d0861024654088e714160d640d4408591de127413140538e4a093c1094039807208a401240398072014c47788e511da2d0427185b111d223ac47387b1097e021467f8145017902165358599050e2d0c14582c5156a2e0c50c8913000a23b447285b116122d0457a852300de239c0b18c0d062e31744a388891502267413881c913a6006c44f870f0cae063c47580cb18422894309808506fe09ea029c02511de2e0c1438563193600e44898005098629ac2cc8b43051623944738a811112022455a870f143202440658c71050a14540378657184229f4166812514d62394476802511de239c28a88e91706222457a8287150200e426b8665000a16c41898c710b322d0c1458089156a2864489828500de02446108a7d0ac60b34578870f0cae0ae40658c9b0442130c02980fb18ba09bc6428c870eca044402c81450455014e2b18052824b33fc675817a81f7239447684dd000a1a1c0d040cb91ca135c011801f11da00942d288e902361ab40b2409181f623ba045c00511ca054c57f8a490c7501be54880578fba1d2201cc0390b4a23ba01cc03904ea23ba029cceb053500e6012805319fe015c47982a7050e0fe447288e70072136447488ed097e0a84184806f11d2015c47988e7007223b425f8005117a014c67f8287004a1c14215881311de16c417a81c311d60b94553406f812223bc17282f30cca03ec1d98aa7040601d40378249141e16dc49e405791ce00e4472831711d900e647488e711da12fc00288bd00a633fc143802511ca00e447388ed097e001445e805319fe1f2c47288ef0cca135c00484dd0a7e015c0a98aff058212d41c3863b0a7a1b4434e869f101e076c2dc821301e6213c0928855114a1d3c11b405791d20a1c5a18a6b11ca239c4448a8115ea032c4d885990516022455a88ef00ae061c23984bb06c221dc0298cff11da137416d855b18e2308464d80250ac612fc00288bd09862a9c5c1824714fa0acc2d88313141209bc62d81c3102206fc675829a80af16c4475403991e60fe415088ef0cca135c07d83b300ae054c57f8a9f0a8200e414b81c30116204c47c82cf0e95015e0298cff07660094479830905420a9c14383f9061e239c47684bf000a22f455384c71232070c045807500da1b2402b841b024e15fc50782c3028201440bc41c381160fe425b81af03861812137caaf0f5624fc1bf8a0518f2249413742db91da048447742cb83d2069c4c4405391de169402988ef04eb23dc47680050bd2062a029ca6b11ca239c4448a81050e2d0c57a80cb136223a42cc828b01122ad400284c309760094610856300a623bc07d818708e60d8443b8b83048e0b3453e8af1001631c404a827506260bbc64d8163144a33ac16582da85df33ac0bd40fb8b6223aa029c2ef05420a1c1fc88e911ce23b425f80050f96009447288ef0cca135c004883d0bd214fc07d88eb05ea0f6424880750b7616e43298a55086a014c43682fb02a60bc217dcaa70d5e1b0a17ac8e711ca23b433284bf09ae14fc2f480050012009424885bb0b72194c21a8053024a0bc40a9877712310bc647688e70cca12fc00288bd11ca182c1f5849904c50bbe47288e711e623b41778c7118420c5c01288e911e6158c47288e70ab6316c535888915020a1c5a18af5019616641458089156a12ec64d82f10b6223ba178c32b14460cec1b08657155e29e43d5893f06fe0c7c4928c79140a28245c1831285df23cc476812111dd0b364728a6b15ea26c41438a8111ce222412382cd11d10b6e1ad827a859b28242d88312812b1eac0e4855b01290b2e12b81c918f22b7213fc93f04fd0a1653588e513620a1424942c58a4e0b7c142caf50b3a2c22137c29503aa0ccc675826e80730a1401c8a3485372bc46068a2504ce00fa143c8ed11ca1584473421999d6063c10c4283800a21c447287cb0aee2604088427f86fe0c7a089ccff022508664988218832724c449f819284f733ac2618273137607541648199066505ee5788245015624c462e86a30ab60bba01fc1c9127e091463c8931007e05ea138c9e7163509be132829a847f156c14342198f5624fc0894193937609cc0ec82c908b105ee13982650609044e67584c3059903de1d0828304f503964d687e915e20914072893118ba1a8c2ad82f481cb281400581c90589001600288ec81572bc4502800b03920b6a04acc5d1409014e3e9817b0226240a002c0e501ee014c150800511ce23d401288e511de158407d866509ae17a42d28519045223ac2dd85b911d2073c1fc83b3028a12fc45b843510fa052c05583df00ea025414b838910f209bc2678a9e815723d445b88e7097e21f41d982a103260fe447483cb07b202ac03a89ec8327064c4c589188327239c25f87b111fd0396002812111dd01ae37f858304fe1d32029c8f3000a0484477400580d6001447788f501ee0d0c57e802480833464165400b98e20ae2002c2fb11ce23942b088ef09ae199447a80f700d6002c01282a70122246425a8153070e21fc5ab89f115fe150425f8053065231c464d8b8314d616644448a81011214dc5a18ab51432) (q (ReplayFast.packedGroup 6 0xdc44888b711d903062d888ee806f08a409c80390dea23cc0468149055e0c441fc82bb050a220c442808b050e23a401d815109621a5c0678073018207e417b83d9035e034c158807d01362ca438f8857006d0a1e2d288ee850b04e401c8285039623a2142c5a511dd0a0e638855b13e909ae03e89aa80eb23c404683f9039601f41ee822102e201d401d82150d2e09ac0674149829223ba101c8f3011a080a13dc6070c06049c25c88ad0f79090e473896911d904e6477813911e623b42f488b7027b225c3e98a62827308dc477814911ce23b447786650bd222dc20e8917061a0a8411c80b709e62c1449c813d05821c343858138829323b42f488b70e0a0522097c8e711da12cc0978602844309ec15d41b3836618420a4c8e709da0522007c00f0022090c4ac40fd80fa03f2049c09311d105e611b800d002602cc24a415f81e223a20a8c97b0e89052647688e712722ab2092c3f90542207c47640f191de00c60188ab711d500be0a480b5005d03161c7842480f3033c2a080c480630494476828300ee072c01887090de21c1c3ba877d0e0623cc046830d11ce2bac1d4866500f2141c0a886fb11e623dc20e828307da074c0788139096d03c647b88f307f2023420e81cb129a01f405989ca80f316f407887248063049447b841d02be00c41a1813f125623c4142403182be23d40188517050623b409288f711ce2bac3d880790cca1f6428384a30b7901e61d48059117a107403b81cb04721e5c1d680790d7e24ac4b8824e80f31e0431b878711e6023425882a107f22b4c46f807905ce2a8434b40798e26189410a822102f100c647688e70f620ea402c88f5024a23dc20e828300ee072c478823107220c4401d803106da0d3c1a88ac309b6283c34b821b010201ec1f88839019e019403c428591ee23b447387b10cca12fc3c0878711e629c415083f90bd60ef20afc4ed11cd049647685e9116e239c4e987b10cca0492049c1cb028623c4049811b02bd024e478855301250a0e11b88ef159e23b211bc41d0055089647b87d3046d055642c8154836323cc1548224815f1534057872e81a723cc1fe81b101a60aea13dc0af0259080e07e812c8353273c27c409180ee2d0c54082dd0eda080c3a48187012104ce3a4897303521512092c8ed0e0a12fc09240fd85761f9448e888c819b023c28580cc81b3036409940f581fa03d41bd4275897e139c2f384dd02da0312137c2af0de21dba12cc7570f5a1032128c31104a1071e0e384f684a308a4460424d91ce23b425f824d09ca10da127c8ed117a10444ba424d91ce23b425f84e512e908ee3c38b3281ab1e7419140d18132034406a8900846f23dc45b84a082ff05fc47b418b9326040c12e417f916e16220b2c8ef004b00944b688ea827b08e445b841d097e04c206fcb1306dd01de03b80ea804b239c06f88e509ae009444388e9023605fc0b2413185fe054c09840df8bd222dc11b8665027a17a406f818a827b093438888e9156201dc04687db1406025c09e84de846f001411b85e9116e08ec3e98a02847708ec0028077011a025c2f4866511ea094412781230e1a1c2c26f813d0b4623a2128c3bf079e01f2127c8b702b109360e785bc847722dc47a800500ee023409185e9046e0934128834d140601f41ef86610476098a126c96f012d09264788c0d0ac6166c33b424784f2011c4844237839610b4474422b85162ad458f8abd1645080e54088e7168601bc4b985250353093440c416f800a23a401a81cb11ea00a402781190d2e033a0b0c50702a1055647481cb0e3e2b4427e41218a4e1db44f78b430242148a0a8c03504b1048603b8b0681f723a44808185072a0582071c001037501e647888e904b60e2408d807902a206d2045c8f3061a04b203bc07711dd00ae01585b111dd00ae01c802b004a23ac0ab88ee805700ac47585b111dd00ae0b788ef00560484476402b970629ac2cc80eb16860a2c47288e711122a040448ab5143230840b788ef0072169457a89b1005629f40128ceb11d20eb4387887709ae156c67f8231000a130c47683170cca326c07183131412079c11f89310d4603ec47384bf0cca001445e87cb11ca135c01c80251232054c04585bf0af2055207dcc5b034203ec49f89bb03521f8c4928c7118f1055641d81550c09038e00288bd0f96239443885c10506038c2df416f800a05bc3e688ef11e6080c1508025061200e411888e511ce08ac01c88f302de239c00287cd11de080c47288ed0cca211453a422b85fe054c4768665108a16fa0b7cceb000a03ac3e588ef11e6080c15080250612317467f803904622e0c2618a6b0b322d0c14588e511ce2a0444480890e1e2ad450c88ed0cca308443b85630a2a23a457a86cf030e26c40378a7d155e05bc01c88e511de239c33280050f96211453a416f99360bfc0a98c71070e16fc1228b57113e27f443889310f562c2418986a3127e159c0d089bb0c2605ba101c039004a239405b84e305b103ae47388e5093e23b2020c9bb008100ce4ef80eb0065079e50481db95e2278c13441c1856621d4144404183821f8c02041a98382010602081a8839323bc03b85b111d5070e0c78a47126224fc35189bb03aa0b240d4c19906650686504827113c628120c9c15311ce12fc21c417991ce13b4556413381de0822092c1330879) (ReplayFast.packedGroup 6 0x23c418e803b04520a8c059825f0106034c55180cf00ca02ec1948389042a065c083805d872a27fa02dc02d11e600e409c807503960234478831d007601b4006801300ba018402d88ef11da033c0d8817f073e02bc3da8afe80db17ac016803900da046404d82110f2e25b4475406d805a23bc03683b9044a23b2036c02d00ea23bc479803911e20c7401d822904be04e42db80eb0396023405481ed035601b410a85b10b4a03f447540a98bd614c204dc8f1007223cc046831d03ee0a7c0b88219027a059203ac02d11e60544476402d807203ac0e588f103f223ac01681d90f2e00e2016c8f3054203ac03a803911e203b40ce81f911d623cc258801107f216dc0e5808d063a00ec15d82210d2e08bc067802d137101d607588f307f200e449b811d03f223ac25888f1002216dc0e5808d063a00ec11b812d0576088406980a903f6085400188b900ea043c154834d06a623d43fb8355104e0b4c22682ed02120b4203ac03911e603ac04681cb11e20044258803b063a0fe411b8221015208540fc88eb01a624dc52f85b7061e1a5c20d80cf0212026c07d815b00e908de15088f283f316c447741d991e602341fc80ed00f90756479808d07f20a84186822083632b3c4764191824e172c0a5418399fe02520bdc5a5039623a20a7c1d10f5609c44fa827e81fb072c0c18a1a818b037c18a80c4801f107406f814f001d01ee03d80de801f107406f82a107f2003c0fc407b816601ea00bc0fd056d00460088017036105be12881d503b103263c381908157073c28980c8804b05bc10a400b801600940bd4095812a009405542318dee09d210cc12d0535062e1378934800b062c002405391c2014a0ccc37d000902be13d80af11ed05961fc86cd11ed031620980c482a3059447b408b8116037a089c8550b1d03e639080df846e00e2051cab50e1e205a035c0df06e5017e01582ab11de109c14f88f301460532015c02b05420542015c15100130bac52582e900be028c477802b016a0abc03580a305d600ac47382af097e23cc12c88ef0d2e08c405b82c70b760022035c8f100d6136c54682c680d700ac4778697170602dc16388e715021b540758b43051631c462d88f30ab630841248a7911e2158c60688bd00d61b540758b43051623c42b18249181a13a40c38cff043229944d68a19156a1c745918af50b3a2c22035c8e915e601ac38e840b156a160c50c89ad0b3a299458487ab14ce0a540cc406b95021b540758b43051631c462d88f30ab630841248a7911e2158c606821d15e61c7455a8a19135a29943d5893f0d0606641418a050fd22a04579871d11d22d0c47389d7117a12fc332856b022629cc1d980f900d629b403784dd0222299c109846f16110a5603781a594720a0a0ccc93f0d06130c14a81d50666066423d82c882db15ac10b4009843a23bc03b8687091e1c9459081cf001222f425f865102da0b3434988570f960a640f683c3034a217c3fd88230c9e23a42e386e28533232c14c88e90c8613ba166c7cb14ad0b1e2d888ea855f0bac47782af0b4a23a2162ca310d4629940ea87ab066624fc19a81988367185c00181b28587340447a8c5b11e633ac4dd86a703aa0ccc0cc82c905ae344c68a87e70fc60e141f48282855f00ac34b88f509d22b2c47542a58d460754164825183320cca118c2eb02a20aac015819b0d2d054647780a30449051e0cd83d081470abc1dc402f85860d3447782a50df20b0c0518231062203c44738151055a051c1a88ac311ea1a5c017879715ae094402c88eb0d3e16aa0a8c34d02a21282152c8f305420a940a884a085872a6c47585b111dd075e58488eb00ee13ea0e4cb0911d601dc5a1831881d707240754005898600120ccc1d7004a0662018c02511de00c42d288e88083009402042b9916e23da0e1c0250385044e012811284ff009413f415d804a05720eac02503a9039601280e4807f009401f4219804a086214ec02505390ac601289f082d305a447b42a9804a27ca14dcae111ed0a4e0128a70850f00941f34285804a1cd213dc9c711ed080e48688f683f300944a64179804a0fb20bac0250525059e01283e282a322dc47b41498e1623da09ec99f11ed04ee38688f682731f4c47b410f804a0f92018c8f7083a23bc018817909b62bf2060ca05050500de47b85f30e0205d2012c8ef004a16944744025850a052447788ed0bd222dc09c813d11e60a840a883f900720c3404682bb025a12c42dd81cb0f2e07e410180b701661a5c0a288e70f8216e400080a104c609ec12984b90276009448e83d9086a04c2012c8ed116e04e401c88ef0bd204f4479802502a20fe4186808d054208840fc820311ce12c434b800104c6094c09380b7028a1c44060812d03f600dc47888570fa6072c10a86ad000600d4433814b02ce220c50a82c70ca223d408786d0850b03044754203829223bc47685e9116e04e409e88f3054205441fc8039061a023415d812d004a00dc47888570fa6072c48b83d90562080c44188e70a32144c288850f091a112413141f98cca239a0a8c8ef00ee16c4475403791de00dc2f488ec806f04e401c81c9027200e401b88970622271c569815103da07e42d888ee83f323ac476813900720524473822911e60a84142831111de1694474803b07ba1e5c34b8aa3057a01e457f40378fa6)))) (q (q (ReplayFast.packedGroup 6 0x1bdc26e88bd0f56275c536893f04e605bc164826505060684189893914e502a61e981f081431cac38d8650813f02544758077030e2e0c5a18b09013e169457a828f00de148a04fcb57012a23ac03b8b4303922e0c04f8a19156a1694147409f9706308404a81d7052221dc53e809f1816158c023409f984229f40088b83012a075c148887711d6061c03b8b4316121fa411f8269013e0b2c0e88a0b0b4a2bd45338a80806f250c01b404798e2011a04fcaf1047d026e3f48a05155e070a04ccb0905bd02562d888ee81070b042e9807d80be13ca03ac5b111dd01ce1fc893680db16c447740658b6223ba00ac015141d01860858aea80bb316c060402d88ea1d4c3f48269051200b202dc2670f56012202ac8e90236250200bc8e9002e04fc478401791d2050c1d984e900ee215c477813f018a1e5c078841d047223b41e884f3021e05d440f8153064a0ca447385eb141e100458984b70cca0004105868d030a1b840fd82c1016e139c2758965002e2ccc1fd824d026a015407a814b035101562f583b309e6239c0a984bf096e0e4c035400b8fd2002a027c0d5143d0126141827e808f0acc122855b15ed00fe62e8c71056900b6498805a804b2d0c4c483368023004447485a511dd006e2b28ae7140d005647a820b06d500460168015007223cc18688ef05422e0c02e88eb1612072403b8187168602340e583f90116075415d803f002208f435e86bb0d82326c54082dd0f2e2ad40518a19008e239c47788ed0cca00b447988ef002a004436086bb0072215c02e88eb00ee0a8404581fb007e1f2c00d88ed0e4a069c00184c3170607245a18b0915020b7455a8a1901461e5c61088e70d7a326c1fc81cb011a33ac62e802511de23b425c8262804b1b4c01283d30792283c076809d181626b42db85a501fa07ac08e87e90fee02544148cff100a21f41d98374808f010c1358b5707a6283c076809d18160182021c8eb11ea0ecc01c879700ee072c04684b111de0c3447688e70072199439284bf0b72098c4b2821b164208440b0809d0a5e054c0234025835e06b416a851e80370174475803911e600b415088e700ee0fe4186808d057607540e588ef04d623b42f58665003600540088c21005a2e0c01c805d11d601dc0ea898916862c2447982a115020b740e58b570eda25cc3cb808d07f20c3415d826b01da302c3f481c9156a28644d685eb11da1f2c26180a311ce1af464d86c10d76022c0fd8ceb10ae23bc62e89bd0356047408d88bd049e1fdc49c82530aca202c0c1401b897e1b4a008c02d11e60a8402e88eb00ee022c0fd83f900720c3404682bb03aa072c00a885711de16dc47380110f9619542d2879700da09ac47685eb141e19940008263097a1b4c4de81ab023a22f43fb880104a500460168b8300ba0724475807716862c2454082dd156a286438788e70b6e23cc477803f002a215c2dc82a1011607ec1fc8039061a023415d81d50396061c47a80250002004404f80a1013a259460588ed16ae11d4332804305e60b8c64d80610032006c032404391d601dc20d84150072072c03988f5007223ac0e58019003600d4067851500aa010c083804f009207740ef839d07360e8c490407384d60f2459584ad012e085403980cf015624ea012c8f50b6e00b401f841b082a23cc150805d11d601dc1fc8039061a023415d81d50116072c25886970a2a1e5c1d98a0f035e01f4069826b123a009401a809903ba033c0ef802b03fd01b61da88eb00ee000c0c880fd02ee23b408e83270fee1ffc36884b3025217c42f58631035d01961d9824680c301dc5a182dd0eda340447983f90072023462e898904d625cc1e485a5128e12b457a80970172299c0c78a0b18e2053a01fc8e7005a017447580770072005c01688f305420174475807701160fe401c84b111de00543cb803f11ea01d4131821b0422028408788ed0bd600b45c1805d11d601dc5a1818711e623bc2d2828f15ea2c245408a6700de12fc01f88f5117a130c67f81c90e1e2ad450c8877184201842dd8039096233ac3e38065164e01b200bc8f30542022c1fc81cb011a23bc18680b709ae13b437d80170f22027c50740758002145c577406d8f62090a032c8f3054200e41868c9b15de1efc0088153181604bc638888b01c900fe02e88eb00721e5c0168b8300ee2d0c0e488f311de1694147870f156a286443b8c210b6e018457a85b90b760754150808b07f2061c5848ceb002a317415482b10bd607ac0cf80ed013e02844768b5714fa2abc60589d9024a2a041c384bf18e21fa405e8243025e24e45338565101a21fc5058a05193607444ef803e80c323bc33288ec80bb16c4477405b92ba0a92016c8ed11de16e42dd897680572a943e480fa802b00b401c81cb11e60234478831d007604e402d801511de00ac06780b511da05fc02f8168805723cc01c88f1007601d401688ef063a018412f87b500ba23cc016807500b60184477802b007223c400a8139016a0bac0b4817f11d9017626288ed044a2bfc101402b836200e447881cd00ca02d405f805d06521ba414f802b11d9019601c81b10a720894476405d91e20c7401d825f0f922a9407581cb00ca065c130805d057a0ff4244406590f60ff45644061845223c200ac039005a016c03a8015036223ba00ac015002603ac0e588f3011a) (q (ReplayFast.packedGroup 6 0x1c742748af50d2e0004198402d800a0fe44a481ed11da12fc3328011000e00b426e80330072072c04384bf00760c44054822900f2256c4608932806700443ce869310ae00e40e58087043e008400c84d1149a1f1452b89bd00e204dc10489a7019a071a016cb430b320a2c01c80870022001c33481cb14c2302c00283f918b633ac1198b83193600dc63884711842169457a8527156a028c50c8a79135a24c400f8b570ed9009e53c8931003f316c63889730936015a002c8ed0022001c42b8033000a137401e80db009213d4475400580660044003869310ae00e404383dd0396001406e80db000213d434b88eb009e1e5c5078068800b16ec0038857003e00cc2dc8965046600e40e58b57168629b42cc828b163e078c0088669170628641b0841508361a4c675808707ba23b43328c9b006e340447a8c7108e200641d78725042622a4388865111d62c2457a8187004e048452981d1000a2e0c1198b430b320a2c58f8a19057e078c1b0865719d631c4440847100721a5c54081f5051224c46758d0111ea31c423880190022076c3d5893f058626ec39382a7054a1d1c4f5400594c2013c6058101000a308401640498072021c1ee81cb00021e5c507806300f500ce00f8233168600e45ab81e3010e0f7447686650022001c3348b83193600dc68088f518e22204238823d0d761b046108725007a29b42cc828b163e2864019836110ee02dc171869715021c44032820b0d1a0cac57a88eb161229f40e08313030e09e450481e70ace092c3d58c0b04ce0122019c011000e19a45c182330072072c5ab8b4311da007c35d86c1007a29b42cc828b163e2864610895b03c6021c64d80371a0231c444084710152302c2218877135a16e410988a912ca1d6c584809915ea1db4013897303a22a043f481c10066079c02d403d8162004200fc011000e1a4c42b8ceb04662d0c01c81cb16ae078c04383dd11da12fc3348b83193600dc68088f518e22204238821f0032028462d80af055217ac0ce87c113b22a0436a828b163e28641b0803d0d761b04610887714f224c405d8b83046600e45ab8b4315021b541458b1f1432276415485eb19d6021c25f8665110211c410f8021003e006449780b701f21064297881f015621fc3da893914da0dc44458089181602e205dc0a91666302c07a887f054a26ec49f87ab128e2c9404485b9017500f6119803903962d5c5a18011000e02bc04383dd006e23d4154819d0f822a0436a828b163e078c5c18a1906c227642f580a118b6215c47684bf0cca087c010801f017a24bc05b80f911ae1064297881f0f6a141c49c896101860dc410b803d031102f667580390396021c4768011000e19a464d80371a0231c44408471043e00640548b3318161d1c23a887f14f224c415289bb127e1eac4a38b2503d602243988a6c8177045453640b9964a026a057c039010e0f741e887970b6223aa050c011000e1a4c00880070cd200dc47a82930bd600e418682a1010e0f740e588ed097e199410f891715de1efc05b80f911ae0a9c0a984190a5e207c283817312722584121803d042e063438b83d680af1fa43d5893f0585009603b806d11d5001e008802511ea340402b81ed11da02840758b4311e22a0436a828b04662d5c58f88ed097e199401288f51a02015c01c81cb010e30342cd8011062200ec638847100320c3c1fc8b8319d6316c50c8475184229e42b18229135a29943d5835b00fa033c1b880b700be044c18b853f193624fc4dd82a51a2634543f389eb106a044429d841900b22bfc3d989d908520cb420d8281000d028649a834680fb08a400c8039020a04045758c9b127e26ec152800508360ca403e89a880f70f4403d821080af00e4478831101d6072c043803b0042006411480af0072308412488f10452158c1888ceb01d62d0c54086d50516072c0438233007630344408471043e23b45ab8665097e2c7c02b830f17062864050800105560a9c62d80a9016e02ac53680c301120414081876d15d614bc4b98c9b13b2026c20d8198815f01a40d7826b119623b406781bd0372015c02f8697061e0aa4105841b05c603dc1a040ab8022137413140a98452004401c83110076298403c831715fe0bf2050ca0f0f2e27e44754057802204e408b40258b4a239c01b88f10ac630841248c0d012a0724475807716860a3c55a8b83143226b402384c319d62bd4638818708e2008400c8b0900222a045338a9100ae1fa457887ab06b6009401b88f1002200e4188803b0396021c010801f11da2bac18b80a0804b326c49f827302de0b24132828304ae009451240a18f6a030a01bc0110d0e00da039c0110072116c0394037806e1694474409f8ab6081201bc8e711da00443348263002200dc5c1809511d6061c03b8b430b4a0a3c57a8b091502299c03781c9156a286404f80391842130c6758c9b1262028425884e918b633fc55782a5137624fc2ad8c710f55028633282630972035c39284e70b6e169401c809511d61e5c03b81cb002200dc34988570f96086c1e882110f8202ac62d83f9011a0c34050899b10ce01cc0d587c50da61bdc45e89bd015204c2055c263012a23ac675809f193624c406b87251706061c03b8b430b4a0a3c57a8b091502299c03781c9156a28646108aaf1706130c675809511d601dc0088c710ab6) (ReplayFast.packedGroup 6 0x1f8c3dd801a8043002463888ef11e200dc6808c0b001a326c00280e70fce28c4003401d89d2009200bc0910135003e35382d702dd002e4758b09030e0502004c02311d6107447780df001600242f58241001e008c4758009129223bc06f83430b4a005a007c8f50b4a23a43cb88e7004e051c4ec40099842008c475800b11de169447483ad083a132411c802107160e3403b8ceb003a326c06f855b001e316c6388b8303ae00bc605844303920a3c50b8a1908ea29e44988b4316ae1db40628797030e2bd44788b0911da00244d6849b0f5624fc01480df00ee23bc2d288e9039600746388ceb0992003c62d8c9b00122e0c274810d023223d467f80fd09861f2c3518989042a01044b989070fd207b43e2801a80530f4401488e71502233c0b384f3021e12fc4ec8a6706520c941f98961141601bc0ca820d034207f4141820104ca10242348407005a1f2c404817c8053008c475800b11de169447483ad083a132411c802107160e3401788f100ee215c06f811f039603143cb801d11da00241e88697042201ec473816709e6043c1b3823b060e275410d80810846276419483f301b20fec52b89011336019c06881b70051008601188eb01be002c47785a511d21e5c00e841d047200bc47888ed06a20d0c1a78ac309b623d434b807b09e6086c473879f0de608ec4ea842302a60364127401d91de03c42d288e8801f107447780df050a0d441a785a502be2bba005c02311d623bc06f800b0f2e1694474400b9706008c0e488f311d601dc5a18b0915020b740518c2118ba2d5c3b6802f1816002436a822b143226b424d803f11da23bc4738665075a08e41fc82a101be0c3404682bb011623c420e817903a6003c2f58a0f079a0274675800b01e22ba4474400b99361e44279893118e202dc01088d702a612fc49c8059039e1064097852f0c0616140658447042e21fc28387ab009a1a7449f8b25137a340403582730fd2002c03f801c801f23bc4798239001e03c42d288e8805f008c47580df152a00c2016cd01137631c463c855b05060a7402081b302b9008e2d888ee804302dc4978082803b006c0204009801223ac2d888ee8013037c0ea88ef0b4a23a43cb80210126239c26483ad047200b420e88ed0012037c03b81d511de169457a8a810e3a2d0c5ab876d11ce23b433284bf17061b541458ab51432028c010801d132633ac016841d18e208e46108c9b00461e140f48153005e016454f843b016e13ac2738a6d0f2204cc62d8a79155e24c43d5893f04e600e447a8d0102ae010460581a4805f2e0c03b8b4315021b5414580df03aa23bc2d28af50e3a2ad450c80a3004200744c988e9030e047c11c83ad083a024c42b8ceb005a31c46108c9b00461e140f480a5005e054c47785a515ea2a0438e807716862d5c3b688e711da12fc5c186d505162ad450c80df11d21e5c27280330686136c47a821b007100ce192832911de169447480c519d6107463884c9075a08e464d8b83151a0e2c605838d135a0714023897312621fa457887ab127e09cc019843f0d0e093a017cb0914ce01bc53e8047126200bc0a988e711da199425f83ad0472008401180270c76179c2f2820f0d3e2a744b2897d049e0a3416080f301de1632017c8f51a02055c3518c0b0fd22bc43cd8032801313cc05382a10556002456183d1028e00bc064821d09d21b9c08c88f5024e05ac4b588bd04a6082201cc63b0d3e093a019cc9b01be23d468084e90d1a0104577805c805b23bc07885a511d1009e47388ed097e199431d857d117a1b4c34f869d1272259421c80ac804b08bc012400d91ce0044006866911e1003600685b111d5004e1fc8300801b169400688ed000a00e447485b90b76007c01388e90b6e06c401c84e9023223d407e8229003e16ec2dc88ed12ae004c02c88e707e206ea013c22d12ae009c016801d002700141c4801311da004414b827711ea083c4c782e0805b016402880e30421009e01d82ed00c20852009c3b511da001401c8311045201d447583b311ea00dc3e585a511d2004c362884f005a16e42dd808f004d00b647388f50d8a00443e585b911da16ec029884f0eee098c03a88eb003e16944748005010a12e455582e70872252c36140278e4a0ce2009c03900761c7c0aa89fb04b500362d288e9007206c404080b30396003400983d111da02a447340258d6607ca00fc0390b4a05ec47485b700a900662ad818e800b00142d288e8801706ac4a481b4800b239c0088005126a053421388ec800f29f40054005804a23b40088007170600e45a18233039600144a483f707f200b405b805f15021b5414581e1003e137400c86d505162d5c58f401994320d840198b570eda30840088669170608cc4b98b4315021b541458c5b19d6326c01b8d0118e211c453e8aaf0f5624fc4dd80270072021c0088669193600dc6808c7108e200642b1867714f224c4152801104521374332803711ea00e46898d150fce27ac41a8111070e11ac02c815313b20fec214841b12a2295a013c0a31816009a00fc00711da2d0c0028039002219a4016892f15021b54145803711ea0fe462d8ceb07ee021c1198b8319363404638888108e229b4044870f156a286400f88810b62060200fc9730cae29e44988c2114fa2abc00f87ab181601f41b8403380722a0401b88f50b02))) (q (q (ReplayFast.packedGroup 5 0x8a406f831111de0024006895b05fa054c00a8d01064a105420d80110ab62a0436a801316860a2c4738563193600145c18c0d0b3623b4332801b156a286423a802109ae145402288e915ea23542d88ceb0016008a010ca6d0012004406f800311de00342ad8c71181a166c5c1801316862a0436a828b156a286423a8a79002a340447a88e71936001401088e915ea072c0638ceb12622d5c3b68133128e027c49f89bb054a264c083825c8047308404d40218b4a23ba00dca8105ba00a458440158012037c00188ef11ce0c4447680110c761a7c2d288e90076072c1188262801f037c001822911de00240068c5b15021b540098b430516239c2b1831100222e0c3b788c103160be400788ef003623bc004800d01be000c188876f006e23d400a85a511d1006e2d888ea801f3034610801b156a28644d68a65013e23b45ab84bf0eda003c67f8d01012a22f44eb8027081e10bc47585e5002a064c0b688e8801f0024008855b18e2000c2b18c0d0b3619dc53c88ef001a326c49f837f000a2e0c0078283140a1fa44b9886911aa0a9467589ba80372a0416e80951611005615582ad01be13a4095401380ee01b447540039842000c47785a511d1000e01788eb00360a84018800911de23c401b88f5000a004c0018001069208d4346820700860852001c009002223c4349802f11da00cc4758077168623bc01b801b07f22d5c3b688f501be072c3cb84e9011a00c45848857001a2e0c507869700f608440d68423043604741fd87f30e4613e403981bf114200544b9802111e2008c0f280030702239c11181a303de1562011c9fd01fe09b411e8aff0aa100865368090802b006c004801111e2215c477803711ea00bc47586930062037c3cb84e90422086c1fd8077011a072c1fc8a0f035a04743f9872b00f6108c0d7869719d600140098987061a2e0c0e48b4311da00cc55a8a19014631c46808c0b001a326c0108023000e03840748631132619ac01a87e50aae033a009c0df00ee072c3cb808d07f223d41d981230026025c00a401b970600bc0e488eb00ee2d0c0198ab5143233ac62d88ed005e23ac03b8b431706302c0eb8443001200442ad8c7111e223bc0068c9b08ea26b453c8931005a039c3e8801b12e602645ab876c80672c2416f40318b7623ba017c5b111dd003e4778009001a326c49f837f144e33ac3f1800e805b002447780371a02003464d800511aa0b12014c5b111dd008e4778009001a326c6388c0b004223c401b8d01000a235444580068037302c3f48c71001223bc47880371a02003464d8c5b02c623f400488ef006e34040068c9b054a003c6898d150fce) (ReplayFast.packedGroup 4 0x2c2416e8ab51432092467f8563193631c40028ceb0986001a002ca81012a004c5a18b830a2a2c2416e88e915ea002a000c8ed001e33ac06f80b518b623bc004800d00062a0436a801316860a2c2b18c9b00222e0c5ab8015141e000400c88eb16120b7455a870f1432001447a8cff006e130c60684750ab602ac6108a6d002d001606f800f016a0054507820b0336017c0598003004a006447583b311de00241148005003a054c00d401d81be23bc0048003000a003c05a80150336017c05980250032239c25f88eb0cca02dc29785a5003e0084474401b803e09f200cc5b111dd0056007805f11de002406f800300262d0c5408005170600544748af500760c3c38e801b00ca051400f800b003203e414384e9003a1a5c176802b04160ca436140199706004c5a188ef0012003454086d505162bd438e8ab514321c3c32b8ceb18b6326c00888f519fe00dc2618c0d128e006449882a51376027c49f401d81be02cc05a801d0005008601d87b505d9006e47785b111d500562d288ee801f316c00788ed0012006c001822901be0c44477800d12b60bf40a9801511ea239c01085a511dd008647481cb0152008406f808111d2072c001803b11de002400283b30f2e13a401282110d1a095412584fd023608540258226804316c4475401b8006)) (q (ReplayFast.packedGroup 2 0x24002800704c5000600082b8801300040ac400780020522002c0010275000e2138001800600044778009000a037c04682a111ce001c2d288ee800f23a40e580a911d9001600080130006001415388ef01be1a5c25885a511d10016610800911de23d401b8c0d1706004c5a1800d00062a0436a828b012a) (ReplayFast.packedGroup 0 0x23b447780030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400082000804000000008000000000000000010084080000460000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400082000804000000008000000000000000010084080000460000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400082000804000000008000000000000000010084080000460000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 54, 58, 79, 86, 91, 100, 171, 206, 215, 229, 235, 250] 0x400082000804000000008000000000000000010084080000460000040000000 hsat ?_ (by rfl)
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j9.mp hpred)
