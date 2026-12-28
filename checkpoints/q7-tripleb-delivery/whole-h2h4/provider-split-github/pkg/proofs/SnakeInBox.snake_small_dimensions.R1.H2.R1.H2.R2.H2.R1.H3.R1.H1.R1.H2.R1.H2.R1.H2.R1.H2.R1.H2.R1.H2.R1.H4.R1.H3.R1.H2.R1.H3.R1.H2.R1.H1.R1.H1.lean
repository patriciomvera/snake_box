import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b633c658c3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f636c6585b)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1da3ac568ab)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d61b435863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f63b47586b)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13e84c))) (.fork (.fork (leaf 0xba15429815) (leaf 0xc758723e)) (leaf 0x1121bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1de37c6784f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12b826))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be36c6789f)) (.fork (leaf 0x19224444809) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb6d66234)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1be35c698c7)) (.fork (leaf 0xde1ac2782f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x15a2ac4682d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ae2644b893) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xd65a5348)) (leaf 0x3883906a0c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 6 5 (by decide))⟩,(bitC h 29 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 10 7 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1de344678c7)) (.fork (leaf 0xce19431843) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x10b139) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021fc3b83f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f63cc6d8d3)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea3646a895)) (.fork (leaf 0xda1ac3282d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722a452889) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16625449883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xced96242)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e234467891)) (.fork (leaf 0xd219c32849) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023c460881)) (.fork (leaf 0x14227448821) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d6394718a3)) (.fork (leaf 0x19a2b44688b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xbfd782ee)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1d42a835) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023c440871)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1b22844c889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xdd5b324a)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 8 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x10aa13) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x10e1f5)) (.fork (leaf 0x1ba2844e895) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1a233c668cb)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e635c69853)) (.fork (leaf 0x1d61ec3584b) (leaf 0x130830))) (.fork (.fork (leaf 0xc611421803) (leaf 0x12222408809)) (.fork (leaf 0x1101a7) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1f63ac7186b)) (.fork (leaf 0x14224446889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xcad8e240)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03803405004) (leaf 0x1c2344678cd)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c4c821) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19623c45883) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xbbd702de)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021c436851) (leaf 0x10c611266))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xa213c2684b)) (.fork (leaf 0x1822c4568a9) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12581a)) (leaf 0x1151c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 2, 14, 22, 38, 70] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 12 0 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x19e32c6388f)) (.fork (leaf 0xda1a432845) (leaf 0x12a824))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1be2844f81f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x1c237c6d89f)) (.fork (leaf 0x14622c41803) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb2d5e2ba)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1aa3144a855)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0x106605262))) (.fork (.fork (leaf 0xca15424845) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1aa2d44a893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xd2d9e33a)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e234466891)) (.fork (leaf 0x1d21a433829) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x5b036)) (.fork (leaf 0x15629c51883) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea39452865)) (.fork (leaf 0x13e2444788b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc357f2fc)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b23544c859)) (.fork (leaf 0x10c177) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1762744d88b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe05b924c)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d633c6588b)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x10714b) (leaf 0x1ee3cc5b8b3)) (leaf 0x1722d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11620c05803)) (.fork (leaf 0x1131a5) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f63bc758ab)) (.fork (leaf 0x12223c46889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xba15422815) (leaf 0x120810)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xd219c23827) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x10ea1b)) (.fork (leaf 0x14227c4e891) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1be35c6789f)) (.fork (leaf 0x11e23445883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb8d6a236)) (leaf 0x1161b9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xba15426845)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x16e27c4b893) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd85a9248)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 2 4 (by decide))⟩,(bitC h 27 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1be3446784f)) (.fork (leaf 0xd619c31843) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x112a23)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3746689d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb0d5a2b2)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ea3746a895)) (.fork (leaf 0xfa1b43284d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xca13422843) (leaf 0x13a2540e815)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16a2644a893) (leaf 0x13866927e))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xd0d9a244)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d21c434867) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x87)) (.fork (leaf 0x10e1a1) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe214426849) (leaf 0x11e80c)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23646b899)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x110619268))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1e638c698b3)) (.fork (leaf 0x17627c4e89b) (leaf 0x143856))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xdf5b724c)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 13 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021842f821) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021f43a83d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1b235c6a8d3)) (leaf 0x17e2dc59897)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xe21b435865) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15229c52889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1a228448889) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x121892)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1c2344678c9)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023fc78881)) (.fork (leaf 0x1822844f821) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023846e8d1)) (.fork (leaf 0x15a2444688b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc214427849) (leaf 0xbdd742e6)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21d432835) (leaf 0x10d613424))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822c456831) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1422644a889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xdc5b124a)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1be33c6384f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17e27c4781f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x10b121) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x18628c41803) (leaf 0x139842))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xb4d62234)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21bc3384f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xde19c17827)) (.fork (leaf 0x17a2c4568ab) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xd4da2246)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d21a432849) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x10413f) (leaf 0x6b056)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1de3b4758e3)) (.fork (leaf 0x13e23c4580f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x11f80e)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1021e43b839) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee35c5b897)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b627c4d893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x12781e)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 5 (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(filled h 42 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d636c678cb)) (.fork (leaf 0xfe17c2781f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17a2744d895) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1722d452835)))) (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e635469893)) (.fork (leaf 0x1d61b43584b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1de3ac718ab)) (.fork (leaf 0x11518f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xc7d8830e)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be36c4f85f)) (.fork (leaf 0x19226444809) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb7d68236)) (leaf 0x10e1b9)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe1bc3382f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x124898)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 2 2 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a233c6384f)) (.fork (leaf 0xd619431843) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021fc3783f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1ea3cc728e3)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b23544a855)) (.fork (leaf 0xe21b43284d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xca12422843) (leaf 0x7a0d40e815)) (.fork (leaf 0x1722c454889) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x122814)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a233c48851)) (.fork (leaf 0x1d21a433865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x85)) (.fork (leaf 0x1c22844e821) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e6394718a3)) (.fork (leaf 0x19a2744888d) (leaf 0x13c848))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc0d7a2f2)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1ea1d432855) (leaf 0x1348b8))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f63cc718b3)) (.fork (leaf 0x13e2744d893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12689c)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021842f859) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1111f5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x104a07) (leaf 0x11762744c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1de3ac678cb)) (leaf 0x17e2e45b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e636c69893)) (.fork (leaf 0x1d61ac2582b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x15222414809)) (.fork (leaf 0x1131a7) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1d638c6586b)) (.fork (leaf 0x1a224446889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcbd9031e)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1a233c66891)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x2023fc778bf)) (.fork (leaf 0x1c22844f891) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x116a2b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x126e46274))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbcd722e2)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021c428831) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb212423809) (leaf 0xbe16c2784b)) (.fork (leaf 0x1622b454831) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023c4768d1)) (.fork (leaf 0x1422644b889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdbdb024a)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1de33c6588f)) (.fork (leaf 0xda19422825) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1be27c4d81f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1c237c6b89f)) (.fork (leaf 0x14624c41803) (leaf 0x11f637270))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x11a804)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21bc3584f) (leaf 0x107607262))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x15a29416825)) (.fork (leaf 0x1d62ec558a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16a2744c895) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x123896)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233448851)) (.fork (leaf 0xf21a432849) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x6704e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239464869)) (.fork (leaf 0x19e27c4888f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc4581300)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021e43b869) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x17e2dc4f897)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x145683504))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe0dba24c)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d636c658c3)) (.fork (leaf 0x10615f) (leaf 0x128820))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13683c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1da394668c5)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x9611421803) (leaf 0x14620c11803)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1de3ac6586b)) (.fork (leaf 0x16224447889) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc9d8c240)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xce18c23827) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1c22844f89d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13623c45883) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb9d6c236)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1de1bc2782f) (leaf 0x133836))) (.fork (.fork (leaf 0x101147) (leaf 0xea1942a845)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1161ef)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd95ab248)) (leaf 0x10d1c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(bitC h 46 0 2 (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 11 6 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1de3446784f)) (.fork (leaf 0x1ca19431845) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x2022043c841) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb1d5c2b6)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1ea35462895)) (.fork (leaf 0xda1942682d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16a2744a893) (leaf 0x140850))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xd1d9c244)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c234466891)) (.fork (leaf 0x1d21e434867) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x4f01e)) (.fork (leaf 0x16629451883) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da39471865)) (.fork (leaf 0x19a2744680d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc2d7e23c)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b235c4c859)) (.fork (leaf 0x105177) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1da3345688d)) (.fork (leaf 0x1762dc598a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1762744d893) (leaf 0x144681286))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xdfdb824c)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 9 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021842c821) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13783e))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1be36c6b8d3)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfa1b435865) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722a453889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x340580a012223846010) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xcdd94242)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a233c64851)) (.fork (leaf 0xe21a433865) (leaf 0x12d82a))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023f460881)) (.fork (leaf 0x1c22844e899) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x15a2744688b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11d88a)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1d432855) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd212422809) (leaf 0x20238440861)) (.fork (leaf 0x1622b448831) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1b22644a889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdcdb224a)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 8 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1de33c6384f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13224444809) (leaf 0x12163b272))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xb5d64234)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1b235c698c7)) (.fork (leaf 0xde1ac3384f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x107145) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1da2c4568ab) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1aa2744a815) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xd5da4246)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1da3ac718cb)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x103153) (leaf 0xc658523e)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021e42c839) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1da394568a5)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x146685508))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe25bd24e)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d633c658c3)) (.fork (leaf 0x1be17c2d81f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f636c4d85b)) (.fork (leaf 0xfa1ec3583b) (leaf 0x114621440))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1722dc5a8b3)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de3ac718cb)) (.fork (leaf 0x11218f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xc758730c)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de33c4784f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63cc7587b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x15226444809) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x11b806)) (leaf 0x3703e0600b91682a04c038)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be35c69897)) (.fork (leaf 0xfe1bc3384f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1622b41882d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16e27c4c897) (leaf 0x141852))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x124818)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 11 0 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233c6388f)) (.fork (leaf 0xce19431823) (leaf 0x129822))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021fc3785f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1da3ac728e3)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea3646a855)) (.fork (leaf 0xfa1b43584d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xde13c1780f)) (.fork (leaf 0x1d22a452889) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13625c49883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xcf597242)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e234467851)) (.fork (leaf 0xd219c32829) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x5)) (.fork (leaf 0x1822844e821) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e6394718c3)) (.fork (leaf 0x15a2744888d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc05792f0)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23646b859)) (.fork (leaf 0xea1942a835) (leaf 0x134838))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023e440879)) (.fork (leaf 0x16e2d459893) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1b22e44c889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12681c)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 8 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x10c15f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x10f1f5)) (.fork (leaf 0x17a2844e88d) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x102a03) (leaf 0x11762726c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1da3ac668cb)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1322240c809)) (.fork (leaf 0x1111a7) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1d638c658ab)) (.fork (leaf 0x16224446889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xcb58f240)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1e2344678cd)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023fc778df)) (.fork (leaf 0x1822844f891) (leaf 0x15b6af55c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19626c45883) (leaf 0x126645274))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbc5712e0)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021c434831) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xa212423809) (leaf 0xba16c2684b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x142854))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdb5af24a)) (leaf 0x1181c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 12 3 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x19e32c6384f)) (.fork (leaf 0xda1a432825) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17e27c4d81f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x240280300400420780e018) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x18622c41803) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb355f2bc)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x10a16d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xca15426845) (leaf 0xda19416825)) (.fork (leaf 0x1d62b45588b) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16a25449815) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x123816)) (leaf 0x19a31461845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1e234466851)) (.fork (leaf 0xe21a432849) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x6604c)) (.fork (leaf 0x1c629c51883) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ca31452865)) (.fork (leaf 0x19e2444788b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc3d802fe)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f63746d85b)) (.fork (leaf 0x1021e43b875) (leaf 0x11161b434))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e62dc598a3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b62744d88b) (leaf 0x145683286))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe05b9370)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 32, 48, 80] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d633c6584b)) (.fork (leaf 0x10415f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17a2744d81d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x115623444))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1ba354668c5)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b635c69893)) (.fork (leaf 0x1d61ec35863) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x12620c09803)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x14224447889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x120890)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xee19c31847) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x110a1f)) (.fork (leaf 0x1822844f89d) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be35c6785f)) (.fork (leaf 0x13623445883) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb956b236)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfe1bc2782f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xda19426845)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x114a27)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd8daa248)) (leaf 0x38c398670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(bitC h 46 0 1 (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 11 5 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1de3446788f)) (.fork (leaf 0xd619c31823) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3344e85d)) (.fork (leaf 0x2022043c861) (leaf 0x138840))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb155b2b4)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ea3746a855)) (.fork (leaf 0xfa1b43282d) (leaf 0x105603262))) (.fork (.fork (leaf 0xca15422843) (leaf 0xea1541a815)) (.fork (leaf 0x1762b4558a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2644a893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xd159b244)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a233464851)) (.fork (leaf 0xf21a433849) (leaf 0x12e82c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x4e01c)) (.fork (leaf 0x14e29451883) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e63ac71863)) (.fork (leaf 0x15a2744680d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x11e88c)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1f23646b859)) (.fork (leaf 0x104177) (leaf 0x110619430))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62d459893) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1438d6))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdf5b736c)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 9 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021842c851) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17a2744a81d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021f43685d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1ea3cc6a8d3)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ba3646a855)) (.fork (leaf 0xe21b43584d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xba1340e80d)) (.fork (leaf 0x1622a453889) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1a22c448889) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xcd593242)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e2344678c9)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023fc60881)) (.fork (leaf 0x1c22844f821) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19a2444688b) (leaf 0x128649276))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11d80a)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21d42a835) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb212422809) (leaf 0xba16c2a853)) (.fork (leaf 0x1e22c456891) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1722644a889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdc5b1360)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 8 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1de33c6388f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x112a23) (leaf 0x1398c2))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xb5563234)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21bc3382f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x102145) (leaf 0x620bc1682b)) (.fork (leaf 0x1622b45588d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xd55a3246)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d21a432829) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x10ca17) (leaf 0x79072)) (.fork (leaf 0x16a2b4528a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de3b47586b)) (.fork (leaf 0x19e27c4780f) (leaf 0x13065927a))) (.fork (.fork (leaf 0x101153) (leaf 0x11f88e)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021e434839) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x14227c4e89b)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1f23d4798d5)) (.fork (leaf 0x17627c4d88b) (leaf 0x146685286))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x12789e)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(conC h 8 (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b633c6588b)) (.fork (leaf 0x1be17c2781f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ba2744d895) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1ec3585b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x17e2ec5b8b3)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d61b43582b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x10f1a5) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x11718f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xc8589310)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xee1a433847) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x14227c4e899) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1922a444809) (leaf 0x13a844))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb8569236)) (leaf 0x1141b9)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xde19c2782f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x20230440841)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd7da8248)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 2 3 (by decide))⟩,(bitC h 27 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1de37c688cf)) (.fork (leaf 0xd619431823) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021fc2f83f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f63cc758e3)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xe21b43282d) (leaf 0x131832))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xba1540e815)) (.fork (leaf 0x1d22c454889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13a2644a893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x122894)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21a433849) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x7)) (.fork (leaf 0x340380600a113826048020) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19a2b44888d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc157b2f4)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b235c64859)) (.fork (leaf 0x1ea1d432835) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1f63cc698b3)) (.fork (leaf 0x13e2744d88b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xdedb624c)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021842f851) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1141f5)) (.fork (leaf 0x17a2844e81d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021f43d83d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1f63ac6d8cb)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1aa34c62855)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x19222424809)) (.fork (leaf 0x1161a7) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d638c5586b)) (.fork (leaf 0x16228448889) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x121812)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1a233c66851)) (.fork (leaf 0x398370680ce18823026) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c48821) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x2023846e8d9)) (.fork (leaf 0x13a2444688b) (leaf 0x13b846))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbd5732e4)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21d432855) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd212423809) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1822c456891) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023c4688b1)) (.fork (leaf 0x1722644b889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xdbdb035e)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ca19422825) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x17e27c4b81f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1c237c6789f)) (.fork (leaf 0x18624c41803) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xb4561234)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21bc3582f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xea1941a825)) (.fork (leaf 0x1d62ec5588b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1aa2744c895) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xd45a1246)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21a432829) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x6a054)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1d239454869)) (.fork (leaf 0x19e27c4788b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xc4d82302)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021e43b859) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1be35c4f897)) (leaf 0x1e62dc59833))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17627c4d893) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe0dba372)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d636c6588b)) (.fork (leaf 0x10815f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x17a2844e895) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1be35c678c7)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e635c69893)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xa611421803) (leaf 0x18620c21803)) (.fork (leaf 0x10d1a7) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1a224447889) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xca58d240)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1a233c668c9)) (.fork (leaf 0xee19c23827) (leaf 0x12c828))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023f47a8bd)) (.fork (leaf 0x14227c4e821) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1be35c4f85f)) (.fork (leaf 0x15623c45883) (leaf 0x125643484))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xba56d236)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x108a0f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x107147) (leaf 0xde19c27847)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023c4778ed)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd9dac248)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 11 7 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1a233c4784f)) (.fork (leaf 0xea1b434865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x17e2844f88f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x12622c41803) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb255d2b8)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ea35462855)) (.fork (leaf 0x1da1b43284d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1422741081d)) (.fork (leaf 0x1762b45588b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1aa2744a893) (leaf 0x1408d0))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xd259d338)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c234466851)) (.fork (leaf 0x1d21a433849) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x5702e)) (.fork (leaf 0x1c629451883) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea39462865)) (.fork (leaf 0x19a2b44680d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc357f23c)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b235464859)) (.fork (leaf 0x106a0b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762dc59893) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b62744d893) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdfdb836e)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a233c658c7)) (.fork (leaf 0xd619c32863) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c23746689d)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1378be))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1ee3cc6b8d3)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b235462855)) (.fork (leaf 0xda1ac3284d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622a452889) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13625449883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xce595242)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1c234467851)) (.fork (leaf 0xf21a433865) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023c470881)) (.fork (leaf 0x1422744c821) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d6394718c3)) (.fork (leaf 0x19a2744688b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc214427811) (leaf 0xbf57723a)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1d432835) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd219c32863)) (.fork (leaf 0x1e22c456831) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1722844c889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdcdb2362)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 8 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19e31c4784f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63cc758db)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x15224444809) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xb6565234)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xde1ac3382f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x109145) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17a2b4558a5) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da394668ad)) (.fork (leaf 0x16e2644b893) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xd5da4346)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ae35469853)) (.fork (leaf 0xda1ac3182b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xc6d8623e)) (leaf 0x3783f0600bd1742d04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x17a2ec568ab)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x144858))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xe2dbe24e)) (leaf 0x1d63346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 6 4 (by decide))⟩,(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2da1f4c56913721b121f3c2eb05ce096a1edc43b08860234230827e83eb231c0fa88cc87b329c4511871a87af29ac129809b01c50f4636886d707450f360df8a6e876f215442782808757189c53543a7925a24ec54343a391ae0e8a1d2c90f120e2a1a1ccc399116e0e8e46d8280874318ac535439f8216043413f439d94e2288c53c439b909229d21ccca77116607e445b4397869e0d5413f43959dc63bca184c3091a890e4e1848d4287230c246a0438f861234fa1c6c3091a790a6614c8c5a87170a6462c43898532315a1c3c29918a90e1614c8c5285630ac462643838562312a1c0c2b118910dfe1588c4686ef0ac462242cf859e30ba1bac2cf18590dce1678c2a867f0b3c614433d859e309a19dc00b183d0b4e1698bcc86730b4c5e5433785a62f2219ac2d3178d0aae1558bac85670acc5ce433385662e6a15bc2b7171d0a8e15b8b8c85372dfc14d82a316e10c9e14d8b6c864729a43e5430f94d21a32186ca690b010b2e53382ca816f299c05b430b820229b2184cd39000234ea183c86d10e22a1a171c1bb14dd00b653680ff005a040a170c96712d209f216fca3f133d0b76539832900a20cc216dc6cb15d21b2216ccba5174e0b5e2de8a7685ab174453c42cf98460a1c61242b19882310c0abc15714dd0ab66188ab518650a9e62e8c5f053b06245374299989e0a346284297981e30345f18aaf17c9002e5e8800b05a20b4c6048297177a2f345ee800b05a60aac604829718162fc45f98be317ca2f645e582d517750a5e5fd8bf917662ab45da400b85ae0b641698bcf05a22f041678bb105662e8c1588299053a0a9c156829700163bc47778b328017002c5a04297852e2d3a156c2ad16b10a9e1538b66853b0a745bb429985322e1a158c2b117290b665e88be085af0b4c16882ab17ea2fdc5f18be517a22f745e68bbf05ab2eb45d28aa9174d0a6e14d8b5b05062d7214dc29b16bd0b4e5e1828b17890b4615582cf175d0aae16882d305560a8c14d8b8117062dec5b78b7116d62d7c07c8b5c85a70adc5c842d185662e7a167c2cf056e0ac45c942cf85662e8215bcb8900062e2a159cb97050a2e62158c29905562e1214cc29d05322dd214ec2a7053a2d92153c2ad054e2d5a156c2ad05623bbc7768b308563002c59f42ad852e2d32155c29905462dca14cc29d05322d8a14ec2a7053a2d52153c2a705563bb47758b2e8557002c59e42a7852e2d2a151c29905362d8214cc29d05322d4a14ec29d05463bac7748b2c8547002c59d429d852e2d2214dc29916a20a6c14e8ee71dca2ca214ec00b166d0a6e14b8b4485330a6414d8ee91dce2caa14dc00b16710a665a3829794ce2d0a005ca63166900260048ae700150a560048ae500150a4e0048ae300150a460048ae100150a3e0048add0015001e0048ac7001500160028a97000d0a360028a95000d0a2e0028a93000d000e0028a91000d00060008a8f00050a1e0008a8d00050a160008a8b00050a0e0008a8900050a065348a65150509fe5338a63150109f65328a6914fd096e5318a6714f9095e0058a61001108e60058a5d001108ce0058a5b001108c60058a59001108be529800a845b28c4005422b945a002a113ca2b001508964ea800a8447274c005420d93a2002a0ffc7e5000d07f63f1800683f71f8400341f98fbe001a0fbc7dd000d07d63ec800683e71f5c00341f18faa001a0f6c7a9000507a63d3800283bf1e9400141cf8f46000a0e5c79f0005069e3ce800283471e6c00541a18f2e002a0cfc6a7000d0676352800683371a8c00341998d42001a0cbc69f000d064634e800682f31a6c00341778d32001a0b5c673000505a6338800282cf19bc00141658cda000a0b1c66b000505862f1800682bf1784003415d8bbe001a0adc5dd000d05662ec8006828f175400341458b42000a0a0c59b000d04fe2cc8006827b165c003413b8b2a001a09cc593000d04de2c88006826b163c00341338b1a001a098c58b000d04be2c480068237153c00141198a9a000a07dc54b000503e62a4800281e3001c2a3800481b7001c2a2800481b3001c2a1800481af001c2a0800481ab000c29c800081a7000c29b800081a3000c29a8000819f000c2998000819b000c29880008197000c297800081930024296800a818f0024295800a818b148400440c389fa002205fc4fb001102f627c8008817713d400440b989e6002205ac4d3001102ce20b800881630b8400240af85b20012056c2d3000902ae1688004814f0a7400040a585320002051c2950001027e1498000813b0a3c000409985160002049c16b000902460b48004811f059c002408d82ca0012045c163000902260b08004810f057c002408582ba0012041c15b000902060ac800480ff04f4000407d81a2001203dc0cd000901e6065800480ef031c0024075818a0012033c0930001016e048800080b3023c0004057811a000202ac08b0001014e042800480a30204002404f80fe0012019c07d000900c603d8004805f01e4002402d80ee0012015c033000100a60178000804f00b4000402580560002011c029000100860028027000d007e0028025000d00760028023000d006e0028021000d0066002801f000d005e002801d000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x286c2694169807629cc4dc804f007200940198023006e00f407a8a6f0076000c141848d02d213b20ccca6f038a2ae41e6416983fe29bc5388a6b14f2288c2e781690efa090412181e50f1e03f439084e50e3613540ab8191038213ec2708199085a07e425b44fb898e29d20b4ca7114f2173c5118a6f02d205e407b84890e3e09bc37b823e82d307fc537847102d209bc21a416994ea29c453c85cf03fe29ac27d8a711446223424584b502d21c6a27dc4a30d2614ec2c1830d07fa1352251ca7114f2288c0fa88cd05020584244872102ae1bcc187447194e229e42e784fb0f1e128c27c848b02d305a423844f994e229e451181f5119a231c14087c702c212d439044ed94da09ac083448d94e21bc401b8a6b00721dac027803d00060094011828314f2288c27c81ff0bd21e1c2e784ed0e36055c0e280fd0c82191c14081f5091a122a27cca6f01ea00cc0118a6d04d6041a276ca7102f203dc39142919d3a0a4474f44c3820e29b225ccdd11bc9121627c84ec851f38ec1478e3c884f3af4261410194da09ac08040f581ea29ea1ffc3ff14e50b565398815109e121421340f581e601440138023082e146414180030046009401b803d009e00cc01d80f314de145c16a8a7314d603d4286851881eb12444dc8a430fde03d413784b9102a089c28d882713520b842d78a768a371fbc4dc84d5105626a417085af14ed14660118025009e1464537826f038a2ae41e645198046009c028803301e6145c28c8417129229e228cc023006603cc28b82d5004e01440118003050613b228bca6f14da09ac08044f994e229e41ec8a2312722c3c39083c30322224446583a314ed13de53a84c1068913b653c844f09af222444883c289a3135c76344c389ae3b120ffc94f14f107ee53981fb03fe204221ac243158a08fa0cec76b03390ffe41a882b10290fbe302860f0c81067635881978d8e065c362419989da29ca079c0f314f5056e0ad84c281ef06740cc86c281e703cc07b82d514f2253c1f7803714d600ec027803d004a008c0018283086a29d41ff8a6f009e009401184c7079910d653989b914f229bc3f784fb04de29c425184d5144613442708815104610b446384350d16122a268c6070c221902261c5170501128e5388a7909461bcc1ec43f18bca16921f7ca7b01e60b5426183ef01e60fc452180f714de013c0128023092209bc27b44c387fe29bc02780250046071455c83cc87df29ec07982d507de0ffc537804f004a008c0e28ab907990fbe0798a79129e00ec53983f1137229bc07b82d5006e29ac027803d004a008c00187ef09f60fbc13784c308de136c40a87730efa1dec428884f0482079426843f18a1a29ec079803b14e6013c01e8037004a008c28c80f3009e009401183f109f1146653c8a6f05aa29ac27c826f14e2288c28c892314ed1466237877d04821bdc38d8157097e070228bca73086a07f440840f394da03cc0278025004629bc0e28ab9079910d60ad843489ff0a041db87eb0f5a205a27ec9a5164e268a27dca6f038a2ae41e644659cde119473844f994de12fc1e644ed904620c440a44e194e6204c588881089af3b041498ec2844f29ac536846f0ef61dcc539850d14de26e452187ef04de136c409881510a207dc11389a91056209c26a422794e229ac141800d12ce0b8425a85e5044e18a42d2864713c6135a26ec1910e4112e601d8a73006e29ac4918a76889f29e45388a23089e23340fa84b887d70fac53543ff94de29c41378a7505060ffc53c84dd09da223427044d589aa29b227bca6f007629cc3f78a6d12a626e416a8037009e0094011828309ee29c416a8a6b050600344b382e1096a17942d2888f14f113de4d089a90d5a271c0e08157094729c453c848b1446128a0bcc17702f21b0a27aca6f038a2ae41e644f393721fbc35889a289df1bec37c827c8917223c24544ed82ae29d40278025004629bc26381c089cb29b430486150c81138e51d8a5689c312d41ec44dd94f229d40288027004629bc5388a23118e131c53a82c9068d136e5398853137a205226bc72103220a0226ac63b15f618f2113ca7109121c6c11384d394422a1a268ca7114da29e421b83d90e420644140864702c218f4411842c898700ec539803714d6248c53b44b9896a0f643908191096f058414044b58dea1bcc13e43ef850600343588a4107de0b844d0446f88de29aa251c71b118e1bd437987c704f90fc653782d50f1629ec25f8a790382055c1f8449b94d61dac2f48622892329bc1e68ab90389123e53c8939119d1236355847182c61b121f5c44908e21dac1f5448b911a09f20e2c1c514dd1226538872516121c72242c15d03320a0223fc85110a62a1a23ec2810f6e2042238ca6b04860c2c3be846f8c462bec310444f94f2231c3e38416889324ac48b83c682bf057c14043f187e229c2222ca7302be0edc14081f9102110de50c8a1f150d10d60fc8280885b29e44678b1f1191109e53986c3102a06741db4399873229da20ec8950dea17bc2d2441b912609f220cc7ef1345105e53a8349159e0d121a4c34914e910563788a7a88270a4c27f440f87fa29d2206ca710ba629e21fcc26b04910fc637883d887df223c2f686fb0b490fae1f58a6b06160f1c2f4892b0c450fb63d7881287d729ac48b85f50c4502de5388a790ba6) (ReplayFast.packedGroup 6 0x37c535432d94e60cc454d832c80e301c42bd8a6c8a8f26cc28c4521876e148414041c3838629ba031ca7505d20ff4031454591b223545434543855e118421f454194d6039c54d80e28a7f27c443d8a768a7b29c42e783d88a7713040ba8496868f1ff42b0881286771ab4359827c84e709cc538878f14d90b462e7863a859f29cc09b813f10210ac61a38a74855b1ad435b827c85570a0c2aa42999b5a0d9c6d7400b855a14ec14c82b1056630fc167800b17a20aac5ec833b052e2fb2005c33b052e0b445f88c070016308229dc2a718d10ab663d8c790a760ab4635453b856630ec1c1838b06eb0a9c63342b386ea14ec19b8c0705660b445f9453b983a0cdc6018bf917f6306c6078ab118190cde1598bef17a20ade14d8bd485670a6c1558bda85370cdc29d853d05660adc29c829a8a7b0b645d5453b8a4e2ee229cc53b0a7229b45bc857b16f514ee53a8a6f16f601cc5bc453996f201c45bd45379a56001c69645359aca00146b345339ae614cc6b982f31ae914ce53985331ae60bfc6ba453394ea1fcc6ba44038a6629b471784031c6114ce71781ff1c6114c674481071d1503f607e8a7a86733b4c14a8ed485a73b6c0048edc85a30aac5ef82d30a4e0b445de42ab867214c416c82aa8a63149c5dd42d9974a0b6453580a9174d14be53c852f1ab20b246ab452f94ea355c3e48d588a5b107c1ed452b94de073403083cc843b338c10e8ce48a4f2ecc2068bb48a4b303460786610cbe0a020dfca730ff6245c2af8812837729bc0dd8083037d148e140828b04fd14863db881a8a3f248448e8a868a37270c4d789a48a33269c58a89a0895f11c425744e58bce15742aa44dd92aa1f42266c5e50bce09f21b7c36f10ae29ca0aeca7114da170c31e815d0e4112be402880b078911a673784691ce1128e1b8836b04fd126e53d89eb163627ca031ca75072e09fc03184168923257c4b0827c88e31fbc1ef8a72889f1924140442587fa0f1a16eca7306620b74221843b0162023413f441b8c5229aa1f7c76b01c50c361cf827f008e03a216ac803101209f2038c07114dd09be2508425087508ae210843d044f1184231827e840b29d41a3834b154207fc53640c390d621d414040bf800a030c05f82e4839702140498456838b22cc53b417991de23c4140415b94ee0a042d583a3117105161028aa50411041e25789bb14e503ce22d8ab908a90146497893f150d013e083803d850200141cf403b8cc6199454340398b5e188a01bc6db0dae2a1a019c6d90dbe2a1a013c8950835009653d80f300a2009c0118417004a00dc535803914de0a0c0118027000600f402780510076056c0798033038a0514538877b0ee6290c53989b9003212443f7826f04d6072c0bc849b0b92147c28c4179844e29aa0a2c417148629cc4dc8a6b14de12443f7826f14e209ac0e5846f102a08ac41389a905c217942e481450b4e18941db82d502f21c92115ca730fde26e440a8a710a36173c53c41e98bd624120e5ca711256245c1e58a79112225242e7844e838b14340ad40fd9d623acc5058a7681eb1ce43998a868067008c01980f301ea0412079c03b14e626e407940f78fee259c4d040f381e607fc0ad8039007600dc535804f007a000c0128023050629bc0f48a6f01e607fc0ad803b14e600dc535804f007a000c00c802500460a0c23880f70ee61dec538850d09ea144413780fd0fde0c3453987ef0ef61dcc537891f09ca182430a85c90c7e0b8428c89a91342271c4e289c310561ae435f81c1150e071440b81570e72072c354822b13e90c3628f85190b92089a07bc0f308e2013c01c8025004600f4537817901ee29c427a826f0912173c53c41e994ea29e418683ef14e2173c51183fd033209bc27284a314f229cc0f487f7118e069c40944a3896a137438d43ef94de05e407b8a710b9e288c38e826f03310c3653c8a7514de07fc5358a710b9e288c2868a4307fa066413784d5061a160c29d86930946223424584b50d5a25a438d89a702ae13340e0422787de089a28fca730fde136c40a8851038a29bc4b381e9135226844fa89c7138a1ae435f81c108fe055c39c822b0d5111c601b8a6b007607fc537815b0072013c01e8003004a008c141847114e2143427a851104de03f424d83ef09ca089a238c1ff08e1126e53987ef0b86172424d851984fa0b8435689a089ff1cf4543449b89fe29ca079c023006603cc2768a6e82b7056c53d4485919629e21f5c3b710290d161a28a7482d3325c656415b807629cc4dc816900a2009c0118417009e00e40128033004600dc535803d01ea05a40ad8a71020a0fac28c85cf14f10fae01e803b004e00dc5358a7302d211240128033004603d4538810507d611bc24d878f0efa090437b84848a3329c4537851902f203dc244826f033114663b5877d048609ac3c783ee82b7008c01980f502d20414013803714d600ec028803d00060094538815b0ed61df412082430dee1e3c24243ef8c1e18141f784d795de1912242ca71004600cc07a8169020a01440018027050629e42e78485082d056e5358a73089211bc0ad8a7909ae173c51188cd1292105a28bc7b7050113ee4688af7119504160828a6c82d305a453d44d3917629da0b2c14502ca09f20f4ca73039607a4409448d91a22be4467444594d6056c2228620838b))) (q (ReplayFast.packedGroup 6 0xc0c182825a8c2311fc39983b68c0f1f1c2e94605922629da15ac2b50f7e29ca2f1cdd91be917866ec8dee8ad736cc6e44333866636722a7cd871b3914de6c38da28a6714dc299453999d233f229acce91a0510262048cd28a6332f4669452f997a33621c2c38519590a9e1538c888a4731bc6444515854e320a289cc6f19050e361bf854f1b690dfe19985351b3d0cce289833306fe0e346a745138a5e3622199c5130666181c68a451389d6181467f44eb899e178c67544cf8812178466a4409881215ac65f4409870a14e4657438586ee0e1464c4377854e0ddc64242a785220a9c6384035801e0034141806b07ce00d21b8c1ff08110dae1b8885d10ca0dac291441193961a52205ca490e8909ee5248668844309ec11042bf88220afa15ec4cf05790e5628a84ea867b145420542798a2a09e215dc51305750a6e14d861085b30a6c5ff82d90a623052148c29b067a0e5460040fd852203f2306c2910c191826304860c8c8b39ac73d46439cda39e2320ce6b1cf118fe7288e608c7b394472f463b9c3e0e4231ccdfd1c2118de6fd8e108c5f37f4707462b9bf6383a314cdd11bcd189e6d48dbe8c4b36ac6df46239b523702310cdab1b81187e1c48d9286133424184461d9a160c2230dccdf19e918666708cf68c2b32d4664400b80163292309c00b194518465ff833c8537184414d8bd68c232f4c5f542d39d960b4a1c5cec905a50e0e7658ece86eb3b2476742b385663232193c2b31915002e159800b191d0ade1938c72856718441ba838b07060adc1598c3c8c230c9c63b460f864e31d2169cecd05a5134675f84d081fb3abc07e460d9d5a03f22bfceab0afd182e754857e85233a1c14846099d0a0a42293ce830a4d100e7408526872739fc1c943919c5a0e421c7ce2b071d0a3e714828f080638d2147c28f1c81153e6cd85358a5e36121c4cd5507110e1e6a98386870335441c045339a9a0dfa297c38d0a6614d46a5852f1ab514d629a8d688a6714cc6bb43099a360c2219fcd19067d0cd668b83348a6f344c199438d8c0e0e3429b8d110a9e348229bc5371a5d181e67d860599ce178e66885e1997615ae6558539992a0e166408377854e31b219ecc1305b10a9e29882a7070a0ddc61a8c1106790a9e1538c608a632ff41cacbd317cd0a8e5b582a286732da415142d3872a0b4c19c8ed885a70b4c7704395872a14c419c8ed68a630b4c76f429185223a6c2988e9085230a4475245278a4e3a642988e8e8a4f0a44751439387263a5c2988e8c87270a4475043918722100c71c4391851e39121c7c38f080638da1c7c28f1c850e261c4838f0a5e358a1c7c5351ae10e262998d7e870f0e1c1c4852f1ac10e2629a8d6e870f14cc6be438187020e1c2978d5e870f14d46b643818a6635ea1bfc37f070214bc6ae43818a6a35aa1bfc5331af10c26184837f0a9e34a21bfc5371a6d0cfe1c9833f0a9e349a19fc5371a690cd61c883350a9e349219ac5371a650cce1c783330a9e348a199c5371a610c9e1938389056e30e41c04327854e319216cc2d9070e0dfc19f8c3685b30a9c63142a3866a149c16c833305460c9c29c453f8ad6013453544079c4a0f8471141ff83fe29b42038a75129629e2027c5cf14da10342e3804e89cb0cec16a827d0aee1392271c4e70a7d103e3fc87ff0fde103c1e14095850a026c04a429f93721062143c28309c9055600082a908420a7a0a1c287030205540a140098012138a01cca6b0bda00e21f8c28507e1177e5118a70883b0a1420e427784e609da1d0ca6b0c4a2bcc1d045dd84822afc122416d851a118c0a981c9029605b20fac1f514f1176e3918a708bb31c7c53845d78e4229c22eac71d14e1174e00087aa85270a4c519451d800a1fa214ac2950a39038e0718a6a8ba3188c53545c38c4229aa2e0c62514d516fe4648a788b7b234453c45bb916a29da187c157061d16e6000829e8b6b22dc53b459d800616722d9c81b14e516c640c8a728b5b213453a45ab908e29d22d4c2850129039e0738a6a81bf037c53540e181c229aa072c0e514d50ca61948a728b4f0a0c01a41c1838229ba172c00505c91696146816c837b06f45374289850e19d2003c00705110d0e1a18a7486630cc4539432f865e29ca195c32b14e5168e4088a728b43204c539459f852a29422cdc81714e50d2e1a58a7486830d0453a4599919a29e22cbc8c714f116564f78a7a8b2727cc53d45918012295a2c7c9eb14f516364fa8a7a8b1727c453d458993da29ea07fc0ff14d9161e3208a6c8b0b0a142d2456f8c8a29b2294c63b14d911ae31e8a6c88cf18fc5364373801214a219bc46708d62a12026c04d0ade29ca15bc373066e305c60c8c0f181a0a5c2c28337182e0a5c6068c0f1832193c5fd8bff17d22f4415b458594d6044c5fc8bff17d22f4415b4337866e16142c3833717a20adc5f58bd3066a149c16c8333054614e41938b69153a2daa2c3c33717ca2fa45e882b68b0b2f8c5f48bd1056d160e1f2890d078d160636e83a28207040c53645398a722df207ec0fd1d6d15fe07e8eb4866f0cdc60242d985b22ea2293c527176d15f640a8a728af7081c55b820a8adb36b41ab8dae8ab7338c3988ce48aab37fc46e8e008aa7338c39b8ce48aa329cc19480af0655153e68f82731a3915366d688571b5d152e38d8a708a93) (q (ReplayFast.packedGroup 6 0xa8c1bf433385461aa4352833288131aa41518408899f1aa415184ce871b0a8c35486a5071a372228ac2a30d521452383c2a30d5213ac67e43858d520a8c1c243778d520a8c1bb42918d520a8c14842978d520a8c14b461580161852304c3390c1103f619c80fc8c1b0ce430645278672149a201c339080518fe383863e8c7b1c1c31e438f880e0e3a1c8c4071c420e423e5c7071c991f0e3838e4e8f8317b42f8827c856b0ad453b47bf8bda17c417047b9890e041c27e47b38302061412d47b184fe089c157843c831b06340c7825a81cb039454c80e28b6b16ec58585b48f5b220c442827c8f571b3457e86c68f5336b41b58dae8f4f29cc020832a8f4b338c10d8ce48f470b242de47a18a2229042ee479f85da0bc412d479d94f61bc4511858e8f37171c242479984a61772327cc0f0c9e30323cbc2a30d5231fc1c2479586a20d4c5424793900e1e4649c89048f1f0e5c162834a8f1729ac0708aa501c917162e28a788f0315c42ac82aa8eff053c02584ad03551de62b68da10eef36046c546d98db232423b8cdb71b7215b46c0854e8d7b26e435e47678a22126a309c4350a22126a005c6a90c261dc463e876f0ece002a3b8c32700151dbe0e88c6a8e0f391c1978e488d5330c40a88c3286731aa453742a3854614fc19c46a58d4a29da203c4070e0e29ca3b4c72514d51d9e15b82b28bf317e42e485848ec709ac04f41f794e615841a381f70af905f60be875d897a125a02fc3b70186105a012c05f004a169a264c4c9097e268a3adc187031226823aacc0f022630323a9c5f90bfa09f201fc03f0b4d04ce099813d08d51d4607d80f90a511d3e2c381310a511d2653d8a230dfd134e57984d280bb009402e85a68e8b12fc24b43f18b920fc239ec99d132e163a39bc1870e6309ac21a472f820e0cec27e472d8ad226e419d81968e5715f40fb85a08e530b1c2dc472783fa07cc2424725924e29da391c0430b4d1c8653685cf09a91bf653983b70df91bde37b85b28e3f0d7413f449989322a12004ca1f00111c7653c8a230b9e165a016c25300591c6e2328e74805b00b42ee8a6e8e333994739471799220774649471599c61cec67242d998fe144a14dcdf31c0d0a5e14d829705b11c4e026856901bd1c461db86928e1f36dc386cd8b1b4113ee64886d51925074664881d11925058653c816114e1116627d8a7888ab115456784588b8b236c2e285988e171cfc14047098142089a15cca77056a298c15c4703814208442bd470186ea0e2a361ccb919811a7e42a869a8d2309ac121428986760a221e4c96707911846671873f19c905e66ff81791c0106462eb81910a9500264e280088b5726e44d043c98f5e174a1cdc4c914dd00b653d802d073629e45388a230d3e0f7c539865514ee07840f186ff05ee0f0c0ff83fd14da173c35185990dae22742d8439b805a29ec53b8a7914e2288c0f081e305ee0f0c0ff83fd14da173c38286d285ef0bf417b825a805b00b41ef83c505e20bb40dcc1e103c6096a0aeca750b562c3c1cd402d805a29dc53a8a7310aa1a6a04fc25902e2090a016ca6f14f629cc53a8a7914e2288c37f815d0792078c53b8a7b14f21c240c2818104b6000455f8a7114461c0c206870514da132430881ff07861a14370802d013e06e2308c9fb14e626e453c8a7114461c0c2e689c51386184444c88a70a3e16f439988210bb6166c3458690879326e453b8a7314f20e8c27c81ff161e0f2424286550b8e148227cc6c314f106e608581b9044e115a0aeca7914e2288c53a87010e1210d41358a6d0b9e252427c86cf0aee0572384ca710e0a29b413584348e0f388c32a8e248d4b351c15a8d4882c3171c2cc81610bad19de22f86a48c2327ec5008a79144629cc3828a6d04d610d40c281890e02096c4dc80010e06173433b8a731372271406c88210c2216f42ed889d0d160d1c13e46778afa1584170827d0d160a2633b82888e071c0c1ec47059446173c29e87038322175a380c18703120a7c4dc89df13491bfe2c58b270b291bf614085210f6e1bde57685b08dd7303c60686e9824e04b413f46e18dc229b2373c28107461b8e3e288d28dc309ac07f46db9bee382a338c06d0ce11b5e09b812f08d51b0e36186d387461662367ca75076e0a043e285ac8d8729e457c85c70d1904e636281390d951afe4d789b7150d1af619d89a08d73396c7338e748d6b061c53746ab87fa0f0a354ce9309923a52353c33704fd1a9622e8a848d4704d409f846a8d4309b4542469f87922b541e2469d9982335a34dca730ace1a5234cc9b90af91a564dc86938afa2c2c2cd415f94f229b42e7859903ea057c2c346918ac209f2346ca7907460a043e285bc8adf08fc55e82448283159c2be81410d8d119e2b78af708cd04ee2d0813b0b6514ee250853a8d1329cc2b489bf0b411a1e2e585848d0b29b413581028d07218c42f8a86844b27142c8420d841a08944d14681876e1ce4308467f8abe0aaa33ec6af0d5609f233dc561055519e6211842104b50cbe4b58a7a86570cac565832e8ceb29ac2db8647075519ce35887608a43148453942d785ae29aa338c03f02e6169a337c78714e119b6535825f0136037a335c1c9039a09fa334c6b1137214622a3c6b10a8d199653d8a0512ba1622331c0410316169a32ec5f70b0919564928a768c97) (ReplayFast.packedGroup 6 0x2fec3aa83768b7f29e42428b1d0b7d251613e87fb0ba5224e449815c927f21ec53b47ad8f5a29da307cbd114da2fe4327837685232f44148860e92771df46d246b9912e1ae249bc7f70ffa09f2108c39704221e52148c291052e193c5fd492f87ea0f541e3492b855e150c55b8442822f042c08b8836894736b42518dae91c70cd46768d0088db36b42368dae851f0a3c72b433591c60cd2275c8e309d50cfe471833e8c3b238c30e430991c60c221bfc8e306fd0cce4718332871b238c1c647f38bd61fca2d3c0690b4d1cae53981070ad21caa494ca6b124615a42e846e194da01bc370492794f62914444858e8fd3053423184408d8715546f540bb99e21fa42ad86c2817302ec05c8440923b29cc1db85210ace1a4a48dc10712da0cbc21d46dd99221b74649491994f21f1446b848c90cb36b44328dae922b36b46d782990e3d244e3668aed0d95242e2e2868c92031d943b68a8687330e6453b48fd8aba09f247cc005050123d605080e88fc3023422145298b9614a21ccc7e107311eee53b88d70f7523ce53a834b15420ac2478cdad018636ba477ca75098e01bc1a048ed8be60b82475ca6b04a623a6535810b1089239e53d88910b1d19d6535841b15d219d2472ca7b12ba28fc45848e39a1e098c68642b3856631fc64346578be219fa328c6510cae0a02470c85706ba29d246fc5cf0ffd19be139866f086923463e3857704f9233e2e7874e879f0f3c1f183d515090b0e16185b88bef17dc2fd827c919b29d403783fd0681232e2d78584919329e42cb8b190b7d231e4d48b01133d2316286818704950f861f08a72918709440dc82408ce729043c385e90ce523062f48760917f107c73e48bd9c0e38242aa8deb0bc122ee49e88b983fe0f1a164c2c914f122464488a788f771eec20348af819e22ba2bcc5790aee0d0245bc253048122d63d680d28873053421c441b883629aa431c15910c5106e2db8647083522ce53689490e4122c644088a4915f0cec14348ab99c6085c67248a7901a203c25a48a5940a162230cc619199a336a3e1c90d110224122e0c80f134105662e081590ba1162653d858916121632352c5f70bf60b820a1c149028518fe2b0881c8c7b36b46d7856d10e629ca1c9c3930c7d0e461c8863e87030e4431e4335866a0e02193c327193d0ace1598ca08c7f1f0c31f43898f8639721c3c3870d4a0e246ca4823870e36423bec3871b1d0e3e70e838e892329e45138a7084c7098c3be8a6a81a7034c2484817885e10cc40b477f84a606e4122472f893e1cba3abca2314e11ca612f877e8e0b1c1453843c98fee0f22331c49f020e1ac428c42f585ea198a1a3c34714e50be617c872889a701a4411446d90ba128c43284d288d339bc738846908d916d62da8a768013251c00446938d2629ca195c32b14e508fe0f2829d0eae08fa36cc6d91925148e2998522883b16bc2e6841c8dff1bfc53d48a3901e203413e489f93721caa215ca230b1510a6214842b04b5226e5028a7a891b123453c472988521ca244bce1b071d224e16a8a74911f0614445c06d0b4d221e53d8b17101e21c6170858e90db129c22e844290d321a453d486b92ba28142c6486990f62824372874890cf29e443d8a230b31218e395828090bf21ec53d485b8dfe29ea103c253040d155e2ab82aa90b30ff41e746898f7a1a22426ca6d02062a7c082484b872618f2424cd831b15208e0b9803e86db0db44118a84908f29e42aa8a7680e301c4537484594d602842a047cb9c0e0a3e3e58e17051d210e648803319250406536806f020120ee051825a906f29ac1d58ae9083520d63c387608b03324464984fb0b011bb637786ed04f920be00f801d181e3034375811714d6193c53648239b5a0d946d7481b9b3221046cb449189221ed42e9436d9b5e36b41b0836d103329d42a68a7286df36b456c8dae86cb0dbc1b28a748fe7250417fc91112090bce3d987308227044c32f8a6a81cb0394535412b85fe0bcc53a87f314e5049633b81250256089a40bc22700f7080c03d8208902b29c4666855b19ae33b2307ca6b17ca183a35cc4030f861ae2409c045102307340d5480b944629c23ffca710e9e06440af43d994e2173437a83d88ff7221c445827c8feb222c3f5c5cd0b091f9e0c7800d05ea01043f34337821e044419b839e8933127424c47e999e6333466b47e78b4e096a3f2c55d05551f5e38a8611050111b62368a84896f06442eb84b70909104e3eb84128fc71f0c72d47e18b6e0a023efc6030c0209f23eec40d0b2d1f6e3788a2313ed1f663c3854a85af01bc27b40a981520b5a3ebc8dd14f11f56023878a8fa7052410147d180de29b23e7ca6f03822a7c0e147c984be080a1b1c36315091abe4dc89aa8d53011c13f4007821e001a03ac30b00ea03fa353cd9714ea36dc6dc854d1b06153a31dc5b3027607f4140444f8c8e113a045c2030116081a039c10f02222a12038c07300e229d203cc07d00f20802164c7c9059229d2307c29705221d545fc45bb8bf61abc2bb867a89a70a34140408388a2116c04186a6880f29dc26985ba8727101c31d433986720e4a147c407051d14ce354860e89d71a9429943818d4a0e02151c6a9054613ac68143878d4a0e1a30fc6a50c3d0c9e3548326856f1aa415b42a785461aa415342b38d520aca1bfc6a90d4a)))) (q (q (ReplayFast.packedGroup 6 0x173c2cc439995120e62547c9150e060db2546ca751b3215b45264a8b83fe219a544c7b7080d2a0e3eb853893c71f5c00189b08707137c4f142d387060b4a540c54514a31664587848493e327c460745358a6a29441514a7f9c0e0e3a505ca0b071d1c5638a852494fb208c6d24a559c161df45338df694a7294c478497b8186168a1c5cd9914ea36344bd8da11b0215b4513437586ea0e2a0e2c5af038919466078651181927be53685cf12921d444f7495f961e1e6a213c95f084d096612c817114a929a614b851294cf3694532cdbb115d298e02583df01bd28961398248932f36044bd49898f8e0c8a4becdf91c151646512859092f714dc513898d0a9a36642a74973997233342754941944a0892108c211041e1e52392c5ed0e4922d66718ce5043a25ca035c06b072e105a3f3c0cf01aa22d2339c76b0ce5050e21181e102851876008800f0fcd0e1e30e838686130c241c3461f8c3a187a268c3090c3d0e0e268838286eb13441ba462992f618a2458c97b1bc522be4bd8de0864f0c9c4c442b38566262219fcd07067d220e64e897c90f31fb44a045658aca29ca1f7c26307dd0ce619c8a7a8c93192453547f19102265a213c879084d1be637c8a7a825b29ac022812d01cd1f4649c8a7503fe24f43e883448e57127c39545bb819622ba069c0cf01a50b3e4588a7a82eb107c0ba84a10e8904de09b82ce87931fc42dd432391060f22165c2c9059505ee1648322806b05ec01a46b99bee1ae2527c90d0f2127a6536807313d22a12375cc0f181a293c37547d994e2173c3ec47079c1637a46fb42c1858216e22abc39f061504c63e081310aad17d617885f482e71e1c3a7416f82e605bc12d44eb8e0e13aa2fac1730be9298623b847504fd11e623c8e6e94bf33b429a43359bd237ca151c2a3066929762d88b130b45296e2f785f304f915ae49e856a94b305a4297442585d2109219cca35140216320f4ca3f0ff224f40f440fd88060ce407e49a9922217ac4d4429b85360e3a4c6cdb91319280e30088a28e1f1c3c5014a57981e04746064a21981e303451086ea8887110c559843c94ab09ac12549f1981a047c4f84a53851a2452528c55b199d293e00286508667149419949658712399a2e8cdad1b5e21944b243ab87561742353c2e914e90dbe4c6836f0d4d29366d08a26949706e412544ab829e12ac26f843a9493136422f843c94870f7c336494192821d4c3e141298252049251bc10712ad28ce4b384b507e20b82518ca6b08c60cdc0724a2f80e61e2a516cd05067d28ae64d897c9453268c591899e914b29ec4ae88a4944f36dc4c64a21851a194250fc07314d9285e6ee8df285cb0d3c17245659246159223cc4791ce128560b48cc29427246c4d14a1182d214c2507cdad1b5e18f44378a86941b36346d04a0b9c0e36846f98a079b6e280e4c68ddc93ff36b41ae8dae8ee31dc44c646138492079430949fd936200143eb4815998620524bac0050a492056666881519ae25d24fccdf30f9527d6680833493e72f8c5358a6d17f2193c20449f182422a12384c4df150911ee387898c88f311e423d827e8acb0edc2b240e58f1629ac022870901c90bd603482f493df17dc13e89ed8aee0aaa4f5c6b10d5d27a6134830a8ad724343fc890486670ccc1bf856b13cf15b46c049e387c60a524eec54f0ad5276e0ff858293b329cc1ef832893770e944dd49d785c2126a4eac9fb10b5274e6d686831b5d19262b18649074127464e7827c8d5f1fbc35746738de219ca4e7c28309c9272e2b489b9032d242e53c89491215271e0ff893d07851e6e53c88db0f351c963778724875704dc1d549bd83ca1bc4128824091970fdc1e983c68e1f366453a8a731b0615b438747258b9a232a303c87709f1056e0ad827c8aff1c9448883c6884f1ed430340fd81fa15fc21347719b3229d46c68da10ee116464a68590871b21dc1c649bb80a224121f8c5af07e126d63dd83989363338c4b08ce49353228c4d3c93d1209155e156855704f9159634985650a41267614582809333053c4ad4997947e20143f9499184c60e824c7c3330ad525ae16485b892cb2174140470184ca090a213c4d1084e1c02305c60b084d256e2738a0508751e5e4ad8bd10f2d15ae4b2856a85472f444ad82a28c53259431444b992ca12e2153cbd1054d0cce5e8895b066510265e8895b0811133e5e8895b099d14565e885148e0f2f444ad8706870b2f444ad838486ef2f441bb429797a20a5a0b4c95b02d118564ad86148017256c0058cb5199513464b584d0884f25ac213498d92ca37324c4c95b196525f64ad8cb092f725946e7438d900a0e3226bc4d70b0d010e1fe83c2806b010c01a45f58086169a1c6c911148e17d43c8437f92b625945e8837f0ad625b41c64977865e1d124baccef197214c24b9c213150914d629a83348df31be44b488e692e3041c4d0420b811e082a4b6cd9706de36624b5ceb909223aea4b2ca771b8629e443f8dc492c729b4113807507ee100433b41df8592077c19142d785ae29d2167ca73059e04fc58985b092c3086c10b827e92b7329c0f28ca892b30f7c1e2495788862adc21f49558caa29ca4a9c0a10af5201e288858c8d73382c35c48018fc6399a32dc801100e09f229cc53909d519666078c0d0cb61964543494f87fa0f1a4a5cbd114da) (q (ReplayFast.packedGroup 6 0x1baa1e7ca7903221b4a033c2fb00cd0e0e085839f06c711cc162834286b3089c162845a827b29ac49185690b8504ee0a684630879043e17089ea812305440a786c880cf1ac409e806714d61dac09d8091125215a42db810f074104f6539849f0982107c166410f924615a43b58a6d07fa01bc260841f059a041c24f84a1032e1b1c02f813d08f9019e09d8a6d00de176453d826b07fa0c2c0868075021e03fc206826114f221ec033841f12c629c437882d71446138c502852d087a053413f82c5093e29cc53c8a7b10f6176416b83fd09821c9c2418583079d0cde3f68a4e84d324c40194261893a140413083828277107c04884c1059a1ac4083849f14f61764538867314d62174539850d0de21e1c2608a790e0a173c16b8a230a7a1c9c3ce87ff02d6259c2c1813b115a2274343845905c20b2455e4091883e02420f6c14f0f91024623a809082cf29cc491856902ce1ebc0f641678bda1dac33e87c102ce1b120f6c1ed0b4104161ac88b4812329ec53886f10bb2117453d8a710de229b41fe85d900ce130424c866504d20cdc538849914da0ff4083849f090629cc2c18487132a29cc03385d914e229ec378866504d229b41fe806f098229e416b84e706c610342e680ff020a0b8413a80fb01221a4c162885686c729c453c8a230de229b41fe806f079e0b24162879b0a2e0d8c0c84487893217643ce8a78866f125c4ab85010a0e118c19b810088bb29ac3df849b144629e21e7ca79144629cc466885704322274242883910cd09a653683fd00de29ec249848712ae1174230846308be0e7c185884d04d209d41e7805b14f2060c51180010df21f7c497894f07c619da24cc85d14f511d63ac8a7b0bb229c4352849b144629e21acc359042511ce1b3871e838f21dc4d3408788e611d40394081810e10f40448081038d11de3f0843a8123043c088839f029a10ec21e84770931021e0488087038d085e0a68217040123061a280ad068121ae16488390681057e49e815e90cb29ec3ab858c86f71e1c378837a8edb29ac12f8a628e9f12e431546ab86a60cb21b1c273156508461a7835504210d7e162834f0699057e3a7815e8427338c672821d1362084c1af836282b71db40ad46a189f61b74140468984ca1a82108c21504210e2e1648204828305045394299944e0e2c4ff8299136214e22a4ca9514c90c6e18a831b0a9118ee44c889d043117665208a7a837f23640df45b194e6248c3448a728a2f29cc02f85b30d36145a29dc2c504fd0a3e703828f0ded04ee09d8a7880cf0bec03344e194e6065c4bd442b924615a4270437b8ed62302033c6b100cd0b5e53d86f108550b360c3850d092d075e0eb827e857b01941a242bb8f020a020adc92102b506fe46a83a30ace17620c5c2cd0571056e51c8a010b3d03764918864818321ac53d40678a1a019c53d8a7914e2288c378892701822b2c0c38976818329e453d8a7114461bc4033892710f60ad453989b902b6130453c8a7b14e2288c0338a73137224340608a6d00de21ec15a80dd00ce03041fe8a6c81bb2a6c3cd80dc82b729ac39281bf05c10376536806f056a29cc4868a9b04d603fc558840d051a16fc46488f70c75030653c8a7b14e2288c378887b148a162c2ff893d0b9e219c44c87271209019e0338a7910d229c2033ca7102b6143403340af842a0802045c2b9057a0302033ca7914f621ec033808b065e29043ce406794f229ec43d8067065e29043ce406794f629e443d8a2314da29cc1fe86f1056a14ec4dc8acd00ce29ac3b58569124613842d881970b460b5c164818a81172b2c2608187092d019e2608a6d07fa01bc0578a7b14f221ec355894f013a0ae415d837b06f2026c02d8067109a0e7c06e808a959b139c42d415b8a1a29c453c8a7b10f6056c393ca7b148226543ce415b94e229e42e7878714f61bc43828a2310f60ad452086730f3a29ac4bf896712d21a943ff83c707ca0f7c09dc21902760d1c393815a93d30b2422b47ff83fe0ff43ff471984fe0e5c032834c8def398c232871883171e6c06141838316060a10cc6f714e5085610c821504fd16c61fe8a7300de13041a0885709c22c4c2d8436585b21dbc515436194da01bc1b2836113d12b260a981c68f57158c1d0813d0f55176601b86c68bab17542ec8b0714e12b1e05080e68d570bec35542cd85760b32562ca471146241255ec5790cf52aee0e985a495370b2454d8340956f1e0413e4ab5832218ea16cc52305b2220a168c78705a12ace53681bb0aad2ac65368557015f02ac057834c955f054c23184548307060c12d486594e615a44dc89370b41215e03783fd119a215c1a647db92ba1f6a0ecc1d303b209fa42ec87b14f1188e6cb8a750c4e188c6d68daf10ca369442e877d0fae27c6676833e92c31cec47c8960823b303c606811d13e1267e197899e94c315945f249f1905e29844f84a678efa299a556c20f0b4927be536878713dd176e3c185da9557173c2eb4aa9837223124a5ca6b17ca252a553cdbb0c5127ce5f18a6b14da2fe44f9864f154314e42ad8972881325cc2048aa0954b15346c14aa18ab614e254fc26b047d284e509899e953b1ef440e4a9b94e61fb441285b2953329d46cb854d13b92a5e1ef83c4952b245414588f095270f5433b4a9194e6248c2af84e08acb29cc3f785649513) (ReplayFast.packedGroup 6 0xa5c1488be517f629ec63f832715a619cc5384ad399f225542684aa1864e32e40058cc50c3125566668a710016186c30c855b19723312275c87b14f1133e26784ea893b12745394815881a12444d445418a8225540714477872e0c5423b440587be0bbc1e34373861607fc40a427584ea10141b944eb954213aa52eca5d14e50516049814482e729b42fb817285b30a5c63582d895a3173c49e8596959f29ac2b48158951b0744537436f951a0dbc513469994e624dc34c4acd83ca1d245384ac3912229ea4c6c9670a31153e513898d12da153a42cc3df10b12af64bd86dd13f92ac6154843a8fbb1f74364476d94d6026c3b643f18dea0fc2555ca6f04d610d2554c7dd0b51176e53884ff0bb611fa45bc50d116d2a8e51184b50b1d202e405849a8a1f0dd428782d28227303c606882f022611b239dc73b14e109de539892304ed2a766cc8a750c42189c4f3877c9417362c5054a9b82e21cc24e7c96705c225a44e740958372025254cca231555249e1358926929f0f7c174894e943705c41fc49d594362752528c50d0e6d23d653a83fd14a11bee37d865c89ef042c47a41f394ea07cc17d83fd00de02b427b47758eea1dac65c8cf90d031c9c5164625806209fa310c6210c4a25b46d245138522144a280c2c5136113fe42988510a0213fc3404a4f8922293a17ec2fd14e921de32583c285ff21dc17f4a93990e28aa123c1e50de2091a548c3e31525227e53d8a41092d09de5398569113d03260648276828329cc3fc8a7313720502544ccdb19e1293652b89fc90c729d46cb854d149905065358a73122e15a44e5814110c51f8609287e0950b1e0c3b0467d8cfa0dea4cec6dd1339298e2368a268b271bc42c94a5194ea0b1c4774a4f82ae1f6251cca4114f5057e53687870b9e057a3edca410fb525c62e7893d03e923f653887870b9e0642265c8fd032d1206197848112e10af653a8397098e0af42ac407b89ce01ea1b9c4cb06e527fe53a8d99122a189a4f7ca6d0c9a24d42c3446788ce29b21f6c92307d927ae0a082809393127c3a2468792d20b842458686825329bc0e68128938329c437887d8902315a436242c1854a0b02024c049102100e601c82e0937f29b44a482d0885710ac53949a5837222da469c5c711b6234a296c0410a59267627d899d03ad1eb605487ad0b0920d63788834852b0b544d2425d84ba0a524a2c27d0f8e25124d4ca5114f1269e53c83a30f8a21dc426478f85c229ea269c30509a515ce17782cc83570bbc4ac414b8392052c0d545598f1e09fa155c5590ae60aaa4cbc1e50b1d258612981b904910b2e0cb88531201062e04c818b0595257e53c85c711b6288c43d895f10cd109e40184268a97055c2a54895924615a44df8a9c90ff1edc40e487d8cfa1b1216dca4105c20b6a3b4c05d04b519463f48acb0275191e1cd84bd118d18b606d80d90eaa194453646118c2229c22f4c5e90b6e248c32385690ed618b2271c4e314f50c9e1938c9105660adc6358ac3192513a65388a7914f6288c274437994ee29e443f83788963041c25843ff87fe29ca1c1c38314e914d629a8168821f2904087439994ee248c1cc46d390ee26a2144c0d105110e161c286d28a5b00443b44183830614b214cc29914e915ae43b856a8caf032c32b45018466140219bc877066d0b461688a6c8b570e6c4e442e7825616aa0aac2e702a90d6644a835882b727040ad486b83fe21aa338c2fd0ce11cfe39f89608b231e342c8472590fa1c924bdc01b002e075a498c021003a075a494c9ef04f900c61a58031068117864cb8a72871f0e3c7038e090aaa37542f04497892e29ea45ec8bd071d0d2653a834915460d2a2cfc77b0b3d1a2e131876b048919fe4dc856903390ab6156827d126e17dc33d43cd90aa16720f9ca7505f619fa094c06507990496537826b0a55048e09281290246089a0f8c1f103e6166a33fc4c1119917c6286868a8abf29b41fe806f00e90ffe2f8867f0abe0ffa0bec41f0a1a0bec0be468b85f6010a144c68b051107760e681dc8caf1ff41568656924f094c554402f838600bc171492582ba03e4349485d90ba29ea490c6f114e11f2653a84c700de1f24477485d85ae2c943ce47158b4e096a2d5c2c910660d020aac2c702a90b6e35885aa833f208440e419b833e066c16d438b8b320e2c242440988121c5429c43598dea17e2161c35904fd0a8615082c287b709fc15783da81c329ac023810d01c1213653c8939091920e63d281d6902b1f7426147e194de19ac13f81530f9d09be0a7826e8f932b441a147c184b60f9c3b4c7b311150d962998a6f18fe321c1b24727998229c466e80ba87c324941f0471f80b60f0a057c4d9015d1c5e15a8a908da70a442998c8714562052364ca6d07fa1b822f6c40d0b31176653887870e0914d6267853489d7333c2754583813607b2296c25b0c96169a28bca6d17f61d5428a450794d6248c01c45018e6a1a0224ecd81153104f653585b702790f961f28768893329e449e8a8883af32446498a6f0e2e075a24bc6f10b1d124e0fb828083d3245c44481e8890f078c3cc448383ca1e620eec1dd0d8d11f6282850b15090a8e5f28a6b14da2fec3aa897282d30a442998c871456144c0b4881519723334151417d894205f223ac0170032006c03140d3926e034c13e445d9156))) (q (q (ReplayFast.packedGroup 6 0x29b45fd87550a452d661b78b228fbb0ff44608ab28e0329e45118841107a1c743ee424f849e1c025abcb210c36212c320852f05a6211c35c4b3394f2288c5994b558ea615aa4b5c62b12d52d4e20c82d296a328b453e4b4f933a2a4a354c78b108a1aa23b7c76f05212ade73e84029147228c19d8ab696871e143c68a868d3f29cc3f7869e956f1d4c55b428f96421b6a07ec28f01f902ae055843c9093208c4248ad495932a9c58388498a9a2122027c04f135120ae415881c92d7212c5a74941856a25aa3c4c789128119ae3358ac904fd2c2e197879c940718bc4be8381168523c63208b408c8714bc321476f8ede2a4a39aca030fea228a153c2970ede0a9a322c64516151c6e72b83890e6a1c6c29788f0969f1b6c5a146b98d7210625a6c41906e92d2e23287969693395c39a4b479b2e29d43138aa50ef92d163e3871c90c729cc6c088628c33186c6f9884b0c322d0e3208897168314bc59fc8010c870b4c73a8642967b31fc5344b3b8c561b6c59cc84b112e2cde3208801161714bc73a88f186ea190e201841887130e2432147e3871239a23cbc7e30c851cd63f18e688c6f37e4706461b9bee18da30ccdf71c1918563cb861a8c1b185430d460b8f2e1862005c00b0c31182630a86188a5f3a9c30444939d4e183220ccea70c150d7e054858481a31acc24940cb81a2032a07fc0ff14e50c062508418846723c453740f585d20d7a061c257046621bc39a80f50185009618080248a47148c297452d81ae14b2175c00d05d528ae5858b208a470a44291492d883e1a6e25f8572839729cc3f781cb05010b0e26382c283970edc34d416d839605b2153c2a71455166e496859a966b12e43174a6394c63772591ca731b022c8a09fc13f0dae1a4a2bec04d0af9218e6c588631bb92cce2e6859696631e240044ac5874e2b12597c06d10d51fce44087f2965b0ad421e4573893e15ca533cd8114e629d46cb854d14cd2cae5f28516965329b43aa8bfb0a2e07f2580cb010a712c8e6c58862892729cc4dc8781092504d627d86dd02692b564118ad51161276617689d8833301840cc4b219b2e29d453e85a293b3012c25682a913b1195e35887bf16390b6e32b82da963f0bdc3b44b1d92d20b8416a87e486df36346d0836e96372a944c74b1999ca1cec6714b178042007c25140f181b603c42e848f9802e006425145a394ca2a9457f413591f2075a097c135025e168a589c2a104fd233e4678a6c878b24c4375411b8caa0f1208cc11b02321d82581cc6b09f62c0a588c07102ae0702587c54f1bb924266438908865729cc17483550655044e0898a2680b329b41fe805905ed247e51388b081ff247c428857c80b3016407f4b0d8d6226e452089a285872abc1614b0b94fa1de2584c4fb0a492bfe6c58afe851f37cc1474a15942a296257fc9f515fd17560ab85d493ef270c4d789a2922b15b453348af9112245220cc4ad020e106453944eb89d627da3bcca650ef222ba567ccb915d917861b785e0958329ac0858ac68c7336346cc87711b4237744588df90c720e047058e0d0aaa37ac6f9495592aa32e439349eb84ee27aa4eacd8b13a9192e3258174909b29e44a4871c8a6b14d444e884c922f0f941e34745830e1d121f5ca73159e0faa48ac9170f2114de6c68536919f1e1c46748f1898e06ea40cc249158209121afc4c700de0ff41af45d191e21744539856d14e9128e48a84a310312c1e5538ad50c512c16539827f072e0cae1ef832a960729a45084b01933a284257fca65115e2b564b68da085630ac456a834295fb0bac12d436594e60d3c1b241c594ee22140e24afb85f613041664025831e009247aca2d1275220e53a801500260bdc47a470989b21c22148c291110631fc2894af994f2173c5704af794222bd663f8a688657011c1954af394d62f8c5744af18ee62a1a577c06d11812bb652c8ad1139106ee537806f04d606ea575c2b715b214cc6358bf917c6097c50d4ae98a2631ac1288a1b15cf29b45fc864f0a292426515876f052d166e484890483fb28443b7853083f307e40fe859a95cb28b454e45bf94f20e8c2df4ae38daa0662570ca7912922322568cccd14210b9615782e495471104565843c852f0a5c4418c7f14d12a362918a15151a31aa340c6150d010a9e56c82a6915f36f445748b19b7a22c2314cdbd0c51208e6dd88b08c43208c31049f59046369a3bec77d0c4127563be8da6867f33bc19f49c999de27d2193c3271989002e193800a85670acc66247ad8566331a3cbc2b3001514be3cb852e8a631e5c29845238f2e330a148c2910a4514ce1488532852f0a5c291415f82be29e2065c0cb0f5915662ac8a7488ef0c4423b49a7954629ea4a2c41f139114d632d8944870b0e1429a438b93520e2a3d5c7ab14d5265e5688a7892e3275453d485985d221621f6c3ed14e51bbe4b88a788a5b03c44d342eb85d614b2144c0d505110a6614c847a89af135c53643f1910a0fc232ec5c90dde19723f6c32f132d062e055818a8caf033c32b47918fda1e4256eca410d4a20d2340c6190d020c2256dc9b9147e1fe44d04ad390122b4a178c041030a0bc42d34ad9852e14ca2a3ca4112ba151a569c5770b7525565388ccd0ab62a221b2c2af065902ee5698533056629c466689550c3e0d946638cdb01752b5e1cf80e895a7) (ReplayFast.packedGroup 6 0x29c2199c251029e29d45208143098e29b436486f700de0ff4135866b11820bdc02c8a71073a015437884e304050aee53a84c714da1bdc03783fd04d608cc1b1827f10761a4a03aca79092601d415d8a6b14de29d453b8a730ad6384c2aa8a7107e233340be8e7d0c9e2f8c2998cb908a6360467c84d108ca366472a82b30ad226e45b2833b0a4a398c14185e70ffa31fc3c0876f13fa33043938cd7145a238c54e893b1b161ddc1998bf915ce07f414c8ad51406374c6ee43e994e2094413583330c260a0c5194333910606e450d42bb94f233e45378a7700ea124c2328e550576143473e8e6302c6059215dca6b14e615a453b89b916ca01d42498923086a09cc53883f11446173c19d80d904c6090429281e50bce1ff40fb81910cea0aea0b2ca7517c614cc65c84531b0213441598c6b05221c9c5168a9d1b3224ec535864f17f22c8c3bb8d8b0a4629cc2b58e130aaa15a44dc8b65124629c466685250a62179c3fe81f7053219d463f86a115aa0cca0b1ca6b14e615a44dc8b651106058c2928a7082c729ac539856913722d9414187fd03722d6413183f881b329ac539856913722d9453883f10676248c5ac846f07d21ff449b816502c614f203ac49314de050c536826b14f237a406c8a7514da0ff40378075098e286c3358059118103666668d991b0233e45f1853319720acc63582910e4e28b449d845309a22a745378a6d14a2398c53b85551cfa29d41fe806f00ea2fec2328e55142e362c3bb8da10c56036456a86db0702190429782d30832100c73a8801112e384c53a8a6d07fa01bc03a8731078215ba06cccb917c60a446608cd71b0229cc53a8a6b0532289c29880f101b1124e53c8a6b14de29d453b8cf913ba124c73e8d991b022f8c2998cb905662fe4536864f054e1c9c516893b08a6134454e8cc1147e384c2888e550aaa333466b8dd309721de4317884b1bd21b6c44b86ae892736646c08be30a6632e41598a6f17f229ac536864f054e1c9c516893b08a6134454e8a75147e28d451d8a7714e6248c72a841f15f605f44cd89810e5631ac59185690eee1a4c5388ccd060e14c429c8dd30c7229e46c08bf917c632e45358a6d0c9e29d40be8c6b0a46333429882991bba366429982b314de0a9c3938a2d12762c8c6c58ad51c2629dc2328e550aaa25f444b87971bd237cc3e58e570fc6124a5b9cacd14f12dc60a18b1e828309ac52883c10e6206240a04b6f9b060e225b1c511147e2d8a5b6c889144612621c4ca2b071123b617b88c08adf29d41fe806f098e2304119827e828329cc535856f0bba098c56d88ed02810d8e53a807506c514ee53a8a6d00de1f2403a853a86c70d8c13f472382e20ba40368722917f39f445f84c10ae5229e4538886964732e463582911982148c1bb8b2296d7238c5154b2391c61e9465c8aed11c627ce308813486670ccc591456b8bd615aa2f0ca270bc22c5c078899d12e50cce5fc8d9914ea27cc1994b6594e61fdc1f64b5994d629cc491856908de16bc2db833b13950a666cc89c90e1a0a624e5ca731372272c4f5430799c633942a987d70e820c1a59bc53319720acc3938a89166e0a9a50bccb917f60a5c6608cd714da2f8c50b88e3139200144d88a570a61197e32f813c968332e45a04a1b84a2286a5a0ca5916ad285e14b8cc117c629ac66b88e313922c645b249dd8a221cc241dc12b118111de53a83fd05d209ac21a842507861c7c44887b30b1a028c05384e708ee0d223dbca7507fa010c38f883b11991e562aa851d9cc6384c2b688230c5e212c320851c8da71e5c35cce63168110e623a82270872018a229c2b30c1511462298adf08a1149643d83f10c890e266c586db1b42225c5138a170711147629782d31bd21ae20fdc7b703f50dfe5ac80cd0a390cce65c8be314d627741bf80f1051a22ac19940d981b2294a12ac2550f29036606c85248a3b28fc20e86d283f707ec28e437f9972277458b88f9094626c41bf477994ca1de458b88f91362238a5b4cacd09ce2ac25acca3f1446107436986f313ad0e2631787cb10960e221bfc82f06fd10266ee840895cf2f8c5738a6a9563078c0dc867915611dde5538b070ada1dda4ebc3f113ad035e65c8be30a26284406b8a6a8f530edc44a45a39b2e29d4516893b0b4629944718b190f512d5e568833e9647377c501428f9c262ce46e9828e949b2d646ee49658a1a063c21a43899cae0e2207ecb211c2639545918a791bba1554317897d1096225c72a84650f2e398c4008e751bd203f2090c12114e521fe1db887f05011c6e25a87488813395453c8de90aaa18ac36d8df31096225c3e5871a81af102406b8a4c8927395423284928c8b0b844d34121937210aa08fce631bd2186c5f1884b16ae297c5088515181e3034423811f02421b6c44b84688c871f2c4b284650c890e263f183890c852c6e6cb8a7516360dfa5b3c5cd13512d96292853096c7384c59c4b3794ae26c2526ccb90a72293426748f194f6288c59b44699cc611a44784b3790f6162a564ca7114ee21a453c46f794da09ac2af419984d606620bac50d02e91abe7318e5508ca2cda293ca7d1591143e19d86ae8927395c73a86f70926149c20c850e96c339f432247f394d2144c5fd87f317c92d7e534851317f62b4c5f245ef8bde0bfa5aec5f305fd2d5e6f48b5696b7)) (q (ReplayFast.packedGroup 6 0x50c53b855500be29ac26385731bd2019406882c5002e26c416480d90252105c10882c71cfa21ec5f18533056631ac14887270ada3664339871d19f218d43188681145a189c25c81651caa384c315884b0ada119402b8d831276299436d88970f2e14bc7318b3e82cb1f043d9853f13220fe20b1cbf90a4601d44f88a7d070e2a74553816302860c7c02b87c082c711ec3ca414183ca06e453882831446275a094ce1314d6193c73e8be30a660acc63582910e4e29d42b68d9908a601bc5fc852300ea374c4f88a7d14560e1c54e8aa70c5e1b6c42588970f2e1ae208aca6b14de29dc0298a7500be019406882c505d2005c06c8e13136237a426385731cfa15540a183c707a60f746e9812917f201bc1358417062a0c5c188888f12ae1edc1138447021209d408a8676825329ac3278be30a6632e41598c6b05221c9c53a80530ada11946cc8e5508a6148c03a89f114fa28ac1c38a9d154e18bc36d8e63167103661bf8a70802f005c00c82bc81a329ac5378a7700a6017c032864f1bd229d426385731cfa15541748be30a6632e41598c6b05221c9c2b684651b32395422987c900620d2c5fc834f0a4626c44f88387153a01d453e8aa70c560344709884b1ba628ac36d88970da5015e18c831d06260f2c4ab805708be01642bd40d186fe29c2047ce13078e0c646e98b6e80eb31ac5f18a6b0c9e148c4718a5f19f214c43398cce80cb29d4263887b05d229ac53686c90dee04040378475110609ac477840d0ab2089c20b82c9051a054c0a6865106a60d4427384d909be2b3455784911192121427183a30ac61984032850b08fa084455d406594d61a2c1d0875911f61c7c179405f94ea014c2b68d9917c614cc65c82b318d60a445208cf90d02189c3938a2d14d629bc53b855500be29b43278bf9164629f4553852308ca3954032841f1cfa37a46e9862b0ef21b6c7318b6280cb29bc53a84c700a615cc73e856d1b322f8c2998cb9056631ac1488a4119f21a043138727145a29ac53b855500be29b43278bf9164629f4553852308ca39546f48dd30c561de436d8e6316c5017e53a8a41147e1444174856d08ca366472a806f07fa109439b84171bd239f46e983190972360c315893b14ca1b6c7318b6280b3093412a405394f6014c53c405594e615a434a405394d629bc53a84c714ee29cc02a806500a601640e6817d02e226e402f851110f6248c2b4849316ca29c451183f10b9e14941f4833b019a179c3fe82870d32106c09481c113422c441b3820d01a209cc2a58489056227bc4f087390e660b242cf8a87129a1c7202fc1710cde29c451185cf137a152c0e0405994de014c5398a6b03d2384c53b85550c9e015447c897b0032005c6c084651b3239545f185331972114c1598c6b05223304393861f13fe01645fc860f168224ec553805f0312061c0c28abf1cfa01d467c808f1646362c7318da1144e2b546f4896a80eb19cc538405f94de29d45358a7702860154032805900a6000c2328e5500be19cc538405f99f2017c288850d1cfa398c0b2405f90f629d4263843504e629c406c8a230b9e098c12081e503c606441e782f7074621ac22c405980aa006400b8d8117c614cc65c8453056631ac14887270c3e27fc6608a6b14de29d4539856914ee26e45b2805303d2384c2aa806511f2000c49184c708ca366472a888307fa37a402c8187030a1ecc73e81b9050a017c131876b0eea1e8467c893b154e398c315884b0c8214bc1698419080639d440088970db6208c5138da114e233346c5852519ae238c3fe81f70fad017e5358a730ad226e45b2892308de2d6439685b702560b9c14083a300be07ea02cc88314d629d4539856913722d945b8828503c60cec03a851102c61dac02c407584d615a4345805983ba0662029ca6f14ea01542638a6d00a605c4092405380aa23e400c80171b022f8c2998cb908a60acc5378bfb14da295c15387270c3e27fc6cc8cc1028629d403283fd0202014c20b8ccd19ae29c40018a7714f2131c1a182c910f61b2420682f7073a121446b87d713e224ec55383a3050a0bec73e8a73064609ac02c85551bd225ec53584651caa31ac33f872d06ee33e40a0826315da384c3d08dd30711015653d8a7914d6015403a867314e101d65388a6f00ea05c40c48185157e061c73e805519f2023c6cc8d8117c614cc65c82b318d60a443938a2d1276114c30f8a9d14ea29cc53581e91c2629dc2aa8cc10ad226e45b2892308ca39542928e630bce1ff40fb867518fe1a842898a5915da362c3bb8de90c56212c320852f05a610642018e751002225c36d8ad505323334508408f99f2144451d8a3514e236646c08be30a6632e41598c6b05221c9c516893b08a6187c54e8a6f14ea29cc53581e91c26193c53b887b1982131c232808f0ee61a2c0f281b912e233344418a0f19ae2fe46e98aa7164614c451582990811023e2e78a2314d60fc443d8a730ad226e45b289230e5a2d6423781bf02561ff42db838b0e3622b4270405594ee21ec5358a6f14ea29cc03a81710ad226e45b28abf030a062449184c714da1b24037888307fa29c418587b303720a1402d80550576144411486450af6033434c836302a6023c0de42bb94d629cc491840f0d16197c4e5407594de01d453b8a6b14e615a44dc82bb0ce629c2249ca6b0ce6) (ReplayFast.packedGroup 6 0x10b205ccb23105e32e45f18c6b0522330457680d101b604d201aca7b006a29e204bce7d1cc62d8a01ac017012e29dc5f185331972114c6c08cf909a229b42328a6f1caa02e40e88a9b0a22142c2828a71199a00d4516877d14d629cc3f7898901b2384c73e8bfb14da2f8c299869f00aa09dc63f81170d9220a4412840d14e2288c46441178fae1dbc6e98cc10972299c66b811e817329b45358097002e29dc2aa8a730fde39f45f185331972114c6c08cf909a229bc1358bfb08ca153472a82b318d609dc1488c7f0e4e144c516877d01a2362c4fa8b071bd218ac05c85111cc60454709884b0c8214bc1698419080639d440088970db629946e940b994d602e4538411593121fbc49c8b5d0bde0b8435e40d990f624e420e8b5d0c89034665c8be318d60a446608a6b16462c2457640b9944629cc3f7805510a226e4491856909b621ec21a829d09fa2714410882711a6272c3bd87730d162a1c0f28970812f29bc5288a6c811f29cc3f78a6b04c609445ac87af024101d653989b90ac9019618288c280bf15d41e64057918e26e44ee818909f9014e2998cb9056631ac148872719822d044f88135105e148a01acbfb14da2f8c2998cb9056629ac3938a89166e0a9c58c8974802f29ec53c8a6f00a6005c5358a77029e12b41288171006a29d4391805900ae05f473e864f1ba62f8c2998cb9056601940ff83fd07ea0fec5fc82a714e232e43938cc110f629d42b684c71b32017c38e867304e609941648cf904821c846668681145a14140388cd70c4e0ac425c8353020a0d5c1a9837f1c26173c433856d08ca39543398cf90482238c282847d01a219dc10884d908260cbc05c406594e229bc535805314ea005c1288171029e12b40248a77006a1c8c02c805700be333465c8be30c9e09ac5fc82a71982335c29982b30e4e0994136837f1c2637a42aa817d1cfa0ba46e9856d1b3239543398cf90d0228b431384b90c56212c03a8351069e26c44718a2b0db6225c03286ae80eb014c6e98a750ada36645f1853319720acc5378a6b0c9e09ac5fc82a719f21a0431384b90e4e28b46668cc119ae29dc2aa8e7d029e05c425682510092074426384651caa0d2c16289b118fe238c5798a7d142214e43b8851c80cb1414234405f8ce6092202cc1b915620554273889116e5015e12887a0806b053c0b884ad04a2012453a8a6d04d600d453c887b16d20ccc124401794f2014c53a8be30a6632e41598c6b05221c9c2b68a7708ca366472a845314d6017c02b832f083e39f4032864f011e142c2828017069e0d5c10980d91c2601640ff83fd17f2148c03a89f114fa0e1c54e8aa701a229c202cca6b14de29d453b805300be0194047801701b237a4282834f0a16084c02b8421083e2b7c197855505d2131c2328e55197204a41a082c9089629c453a821106a20d4c0a0887b0ce6288c2c4845909ce104c3448059041215ec124814d0f66025c15e40d19bd2155443d83f10b9e288c2c488670ece226444e86f31ba60e246c18569137224dc40e401794d629dc0298a7500be015c032841f1cfa119472a8115002e07fc1fe8a711446034200bca6b14de29dc0298a7500be019402b84c705d204546f4841f0aaa119472a8cb9002e0d141a48501025104561bf8a70811f29ac53b805314ea017c5378057084201940a0841f1cfa050c197855510f60ba426384651caa32e408a8355069e26c4538867306fe173c51185890bba139c131808f17f201bc1fe826b11de1cc4212857f0592061418a83110e3a11643db84390c6a228408b8108811f384c6f48a6b0c9e2f8c29982b318d60a443938a750ada3664229852300ea27c453e8387153a2a9c04781ff10ce228444c8dd308de0e242b48d82822b29dc032887b022a0b240b181ff0e3a29c20b1c057022a398c53a82c514d629bc2638a7700a60ba46f480650c9e107c73e855517c614cc65c82b318d60a44393856d08ca366472a8453002e0d144d880d900de384c5fc8dd30a4601d44f88a7d14560e1c54e8aa7167504565358a6f14ea131c53b805305d2017c02b842100ca050420f832f119a0814158807100da19e41428a7110f629ac33985cf14461c742c488670e42177424d89fb11aa228444c82730f0a1e34131823f08de1afc4d0855d039e1912032ca6f14ee017c02b8adf065e014c43d8a7505d2131c53686c90dee01bc23a83fd11de10342ac841705921134225814d06a60d44032850b0a0a084443285a509ce074c23e84130eae1212032c05314ea0ba4536847507fa29bc2638a7700be015c37b8559051a23bc16486c9081a09ac1978a6b10f615fc5388b0b1446162423b87ed090a165c2df88fb0d1622841d5405794ee014c53a805f14de015c1fe8065098e177c0ff85731cfa119472a8a7101a329ac536864f17f22f8c2998cb9056631ac14887270ce633e45168b2314d619cc67c85cf14ea15b45f1853305660a443938453070e2a746cc8a7d154e2fe4327887b0b8a07d43508c7f099e1dc43ca406594ea015c1fe8a6d14d629dc1bf8a7080af37a45378a75098e014c2b98e7d14d629dc02f855505d22f8c2998cb9056631ac14887270ada11946cc8e5508a6019432780d1058e0b1400b89b101b2045428585050252105c108814102c629c46e981150a1614140298a7505d232e472a8a6f08ca))))) (q (q (q (ReplayFast.packedGroup 6 0x29dc53c8a23093500ee53c8a2310f623c44b88a01150e00ec2a289330bda13b206bc3d10a8902e6520806594da00d4537826b00ca12b4128817113ba17d412481b914e207940f182a914ee19e453c899911e1019653b8a790aaa02e403280571b0637a45378a6d14a239f467c8e131cc611945f185331972114c26882b318d60a443938a2d0efa39546e984b90c56212c320852f05a610642018e751002225c36d8aff199a285a06aca790b12269c40187c70ba6227424640b994d629dc032801714e229e449c880516ba17bc170888101b2162406a87c70a6902d60f2880a812f31ac5fd8a6d02261782032ca7717c614cc65c845300ae360c67c84d1056631ac1488727145a1df45378a6d17f639544ee81871cfa29e46f4855508ca374c25c862b1cc62d8c36d8aff00ea31fc289405d81fa29b202cc8f9042a0db202bc9b9002e1fbc0328a6b0ad2016402b850d14f2017453b408f94f225244468b4480cb29bc00b803500ae01644dc87ef14f229ac2b4808f14ee0176032892310f626242f285af0b9611bc02e88370ef61dcc4fb89a30c9a10dc4e28a80811f0bbc0c3894480cb248c2b489cf011d016600b8a6b00ae193c01a8a6f1caa2f8c2998cb90566144404b814f03a212b45208a3f19f22a6c709825102e22fe453882a719821c9c3408a2d14f237a4511846500ca31fc53b8dd31cfa2b9c2aa8af9159e398c31084b90c562ce436d8b210e4620fc02c8a251165025e00b8057016a29e451a8a3b14d61fbc197841f14ee262402e851b012e29c205aca7914de005c5358057006a2c9c51a8a3b0fde1a6c53b898900ba146c5388097931221ec4dc8ad31446173c1f884b5135209f42a282890ee606fa02eca6b06760fc4538405794f2015c04b8a7710f601745858a7080bb02d400b803500ae017404b8a7714d629c449184ad029e1bc43928a2309c610ec15a87ef0ad226e4279882b05b502d6537803500ba0bbc0ba40979482015a02ec057002e29ac2b4876b00ba025c01a8a6f083e1a6a04bc6690fde19fc4dc896912ce1efc53b89230a0e0e840ac813110fd0176520805794da00d4537826b00ae053c256825102e229dc2fa824913ba2ac453881e509ce23c453c405794de119467c8bfb14da005c2a680351caa2f8c2998cb9056629ac635856905221c9c3408a2d14ee248c5288e7d1cc61fbc4dc8c7f0a2601d4310805701fe384c02e8285011e259c19d89a314f237a443d8555012e365c53e8aa70c56212c320852f05a610642018e751002225c36d8b211ba5025e3808a70811f26e43f788c70d7a025c191405d94de005c01a8a7719f22f8c2998cb9056631ac1488727145a2fec63f851300ea1a04310805714f2262443d805d065e19e414189a714e10176537803514da33e45f1853319720acc63582910e4e28b400b8e6314a21fbc5fd8c7f0a2601d4340862114ee015c07f89b914f2155443d8e7d08ca395402e829d134637a47098dd3097218ac42586410a5e0b4c20c84031cea200444b86db16421c04538405d94de00d45368cf917c614cc65c82b318d60a443938a2d002e398c52887ef17f631fc28980750d02188453b805701fe37a453c85550172141428581430f3e384c73e846504d6153472a808f01ae169c034805d064a13d44ab80b508c2089c4b1811d13621bdc0ed8d97192629f466684cf131e2a9c1b7811681af29e42aa887b1bd229bc0a180350f3e384c5f1853319720acc1488727145a1a043108c7f08ca2fec53680171caa096c08a81ff07fa365c53e8aa70c56212c320852f05a610642018e751002225c36d882306de29c44af89190d42333406b41159c2629b46e984b90c56212c320852f05a610642018e751002225c36d8b2101ea131c37b81bb0229045e6ef88490c31045616387188173050c3cf8a51137239f42328e550e620a743d98dd3099212e431580b881ff29b45288a6b022a29e204bc7af033d015e5368a510fde398c5938057073629e46f48555022e374c25c862b14da29442888a3f1bd2398c73e84651caa03fc1748b210db6025a08bc51114a228fc0a189dd030a37a473e84651caa1e7c12d8dd3097218ac05c40ff94da37a42328e55051e03f636483fd0e3d03464338a7081730a3c03783fd084a0b1c18c834c811f0aa4190871480eb2f8c05c4035806a29ea01cca9914e100d65358035007219cc538403994f2005c01a8a6b14ee29c401c8a2314e61fbc02a898915a621ec1f88a330a1e208457c403994f22f8c2998cb908a6360467c84d1056629bc53580350c9e29cc00b851100722a6c5fc82a70e4e28b43be8ccd1982335c53b807511c6362c4fa8b0700ca1fc453883f11312374c04740759632184403a408f9cfa29cc3f789b900aa0cec27e882d01f901960b881750606019201cca7914e629ac2b48a77124600d400b887b0fde023c51d8a350d3e26e44c48b5900aa136c07f87730a8a10dc23f89fb073216d456680a90b5e15ec19d873b03360a4a01aca7b01a200d400b8a7714d629cc4918a410ad21dac3588669007229cc3f78b0d13720ffa068ca7b14f200d4535801714ee0344250841f14e229cc4c4887b14821c943ce864505ae25fc38b899881a329ac5398a77124600d400b85690ed61fbc520867f0d3e015435889b913d60fac2228167027a051c4d588271042) (q (ReplayFast.packedGroup 6 0x24f417f433394e6129435542ff8bd60bfa18fc8091006266c4ca89a6863b398c72a846510022d8218cc74f15fe0a4e42586db112e082673184650411093648f824d04a20a4a18bc5cf14461b9a18ac07301d10c4e49c8606862309345038117052502c60588624860f288c37742ef8a2a0bba179cbf918d629a458182ef97f229b450883c502f90b9e63582b7164229944718b1701e22d3c34e41e99b2e29f40f442db962e03c414a8b0085a7281c15dc2950a710ac64718abd054d002e193800a854f285414ccad113910a5658b88f91361094636d81170aaa09420fcc6db052507a66cb8a7503d207e4552870c84eb365c53a8a0d04e90a0642582808527212c44b8208851f298c6f941fd8a6e2c3a0eec1dd0d8607f2104c8010f2e0822143cdf30453365c5264209841208a45a9427796922d2c104837504ee1062140c6db0c82225c104880104522d3213bc465045109d648f8aa503a509565038aa5161d09466ea8a06849b37a40fe423f8a661dbc537423994de2b6448442299cea2ada10acd8d13e9082673e852e83fb18a430d41fb8972186a0fccaa70c5507a6314862a83bb18a431741d38a9e22c20e7c4e712de2cb20e2c9d714f504f63228a7a81ff03fc09e419b8e3629ea0ccca4113b905f60fe8a6e82cb0ac453a415993b229ca061c239018503fe0ba8a8c81b30e1c5a340d3945a1a045a340978be61f9203ac805033205f43fd405d908624cc27c403b947a056200bca7b002e290402e803b002e29e45388a7b127e217202eca7914ee21a453840358ba2299200bca71002e00d407f8a6f04d629ec0cd851114d629e453a81c5153600ec53b8a0510f62b3434584270aaa32e45f18533056633e463582910d021c9c5168b47136603646f489dd031228fc7098e7d1b2e398c069895f0e362fec2ae819718fe01742898d8300ea24ec6c581651b4218ac04b8ad50db6225c1c886431be637746e941c594a229ba07fca7914ee21a4538401794f229c453d8a7701fe21a400b40ff94f229ac01a8a7514da034e53d8a0510f62b4c213871a806b00d4538405d8fde1ea201aca7914f629dc01a8869002d00d653784c714f629dc5028a79144621ec42d86f50de6066c59380d9038a0ba428889b300ba29dc53c886914f62814511887b10b6079453781c5033629ac01a87a104a231ac5f18c7f15d2374c67c853319720acc3b78727145a1a0466084c70dea1bcc06c82e91c2615542888e630c9e073c2f384cd1b322a743da84b9080e16045678a2b0c5e22fc6f486db112e0e443218df31bba11ec3b88937112a034c4b98357059223cc5fc405d94da017402183fd14a201bc54f82f301460d043808294806b29e453d8a7710f629ac50287bb1ba633e45f1853310d232e41598a6f18fe1dbc3938a2d0d023304511885b0dea1bcc0f280d9038a384c2aa856d0336144473180ff0c9e073c6cc8a9d117e12e46f4862b006a24dc6c1893b14ca1b6c44b83910c8637cc6ee847b03a603d4574899d159d00d65358a7914ee29ec5028a2310f6216c37986f5033614440e280ff039e26cc53784c703ca0364174803507fa09ac54f8a1b119a15fc34582c90c921f9c26589b4806b29e453b85551ba621a465c8be30a660acc67c8a6f18fe1dbc3408727145a29ac53d8a05144621ec42d86f30dea066c28881c501fe073c54e84b901b237a431588bf1b32193c3dd8cc1147628d47098e6317f22b9c09e8a2b0db6225c1c886431be6377423d8771112a0c1c01a41d3997229bc5f1853318fe1dbc6608bf915ce04f207fca6f098e079406c82e914d629b402e804307fa09ac07a8a9f143603fc2bf86f701461a2c38c87ab051a26d20e7c42713a1071653d8a3f0337066c53b8a7b007629e443d88a514e1067e53d8a090dca23c20cdca7714f221a45384199922224e44028a5b120905f649c8b5c82eb0a9c53741678ac6167201ac539199a00d20b2ca751b2e149a0b1c5790b7505664a38788828f296c45741419372159201acc7f14de29ac536864f006904f656781d1164504a653d858f164a162a06cca7101b1047e08f828081b304a453c8a6b00760362098c87b1149036653d8a7701b221ec50286f30e91016658b8058825329e4538886914ed047e0fc81f108b1047658f827e822f0cd431b41158e761c2a089cb6d14f103fe53787b3155503f63d289f281b329cc53b85b10f7a248c50281c5126d015e17d875c807729ec00bc01714d600ec3398a70806b2f8c5fc8ae703f9005e00b803b14ee29bc01a892d00ae29c453c887b129229ac56983f1011e288c2e78a33123212d419d827d135213ac28c828911b223545008899114226bc1d1844f1686158c2e1800915e102e6256892a80af29c453b8a790aaa21ec01d8017129237a4537803514d624b45938a35147614445698be30a6632e422980571b0633e42688e7d08ca395415983f112be023c51185cf12321c74731827d096a26a414488d911aa1a342e8844f006e15d42b1859d10c220945a18d9709aa189c54d8c6b1ba60a4425c87270c5628b452a8b6280cb050c3d9879f0ed100ee538803b017201941978a770de2126c5118a78807729c453b8a6b14de005c01a8065017229e434d86b10ed61bc43928b3101b21efc4b482e10cae1d8416a855d00e21e0c4fb803b0741036603286f10172) (ReplayFast.packedGroup 6 0x21ec019832f14f6005c00580c714ea0bac53b80b5026219e404d8ac900660cbc53d80170016031c53a82eb14ee02d4129857b0dba324c64886d507460ba428585050422131c33c80d107660d140d7879d14e1034617483df14f60f2c2d481ff081a0342098c32f002e1e643ce8a708017031c6cc8a7500660cbc53d80db002e384c56482530dba31fc65c83270016324c64886d5126225ec5398d81152a06d435886b30d5a1aec67c848b14e2333426889fd07ea269c54486270fda1fdc5168e6300ba06bc323893b08ca2fe411c869d11c61c3448f81db1baa0c440988e54836b29cc06d89b900660cbc53d89a101ee1ff40da89a714e1076e53987f7137229d41918693059207c40b2835d133906d653d887b14ed031e538823a806700cc53840bd820e26e44958a72810714641138107137226cc4ab82af14e5013e08389b906ca29ca019c04f14f608ec53a81b514ee013c11d85cf14ea29ec1fa8ac9002e094c36e8c9319221b540ed897b10f60e8c22c8867059207fc0198143098e020c53d887b13c21122041c2430f32142c28281af06820ebc1dd82f703be026c2d480c70af601dc05e808283bf2b240a182530dba324c64881db126225ec222809b0b5215ec03b873f0586087c11084e8836b29b436486f7036a21ec53b41b5826a075c206823b14ea0ff4037801700ba29ec1fa81df0672075c002813514ea29ec1fa80db1922324c36f812b05d229cc4dc89a109fa08bc2d589cd09ba06d453b4339898e23020efc59911b629da0dac1df0f3506be0d781b50491088611084f0806729ec43d83390b1a27ec019413194f604c453b423b94f60fd436e8c9319221b5411d80f114ed08ee53d83f5002e1b746498c910daa24c4536826b081629da078c87b12150176358829d0459013e027805d14f622445668a7103ca324c64886d5089229da02eca7b009e29c42e783f503c6078436e8c9319221b5453b887b0746111c06d804f14f601744ae8ac914e20fd46498c910daa1b7453b8dd310f60e8c72a85cf12f627f463f8cb9064e333454481e303c2211c005823b19f228b41c383a914f621ec2e783f5002e384c07883e514ea366454e844507be360449d8de905250ea64ce890b14e2078c0f08a75098e0bdc160844503720ea45774447888e29d417b89c710cd11262e78a7b0dba0e8c4b88a0110ce00ce64980331921111e36e8c9319221b54485444585ee29ec54583ca87cb2524371405d94f602d453b404f94f61b745388a6d04d60fd40f181e11262005c6498c910daa013c11b83f9081629da027ca7b0dba29c4536826b07ea078c0f081e51262005c6498c910daa29dc43d83a311e225c4500805d0f6606bc027888280bb29b46498c910daa1cc41f286dd00760172205c87b00790fe61f28a6c807b0e8c53684f9135207fc01e43e594ea131c03782f70fb90e764448a7a806724d44a680328733127c1ed416187ea0582134cc931922250c13442438de20fd42c5422d84a60fe20b0c4b50b15036e06d8a7b14f221ec53b40db82c229d453d850d0dba324c64886d50db225ec00b8a7107ea0e644b4896701b6019c53b40db959229c41fa825314f2061c45b8a510906090c5668a6d04e6173c29e8039061e1cfc116868f0d2e102c26e874301b605ec25b43998b1e1064241416194e2143453d8a79030e0fd41cc884d12921f1400b86a10cde05843788482873329e418f8a7b0a1a1b746498c910daa29b41358a510f3a005c197897f130e094c496839d14e61d1417e801f0516157c4ce83b70d9e0cfc0ff84490e550cfe0a28ac107ca15f217ec13512be29da0e8cac919722fe411c869d073227240e882f285df272447183910a61017e5398a7914da25243f7805f12150ab65fc82390d3a2b64159872714da27c419f88ab0dd62fe4177417394da29e42e781730dda0f3a09fc94905fa271a08fc3df088903e653989b9055a09f449b857101f2047a02fc13f02661b5c02f444592921a9c45d443b94f2173c24c88b90b3110e64978a7486cb0ba41b24115822a29c2021c2f7008510de539895f0e2110b61f1825c884f248c2a044258e0229ba20dc5e917c9040e50a80fc811b02340a68aa2807b10342e3803d0205106653d83fb092d10262048a7a882708e434e440f8e4e034a204c3fb0b25082e53d86f107f622045228128811302241054407949e115a201c6010c060b8452286f107f6126c53b43fb944629e21faca2314f10fb639388f486b729cc6c1856d0176189a109c1b90fa6096a082c10506b6084a1f5c7610f060e921f4c2b30e4e2a2441c8a9287bb24ec14943d3804200740ec8aac87a3374c14943cd94e631fc4dc87ef047e08e45f28bfb15a60fc41708a730ad20fb41f886bc878b299c0fc43ab95a628ca1d0c27d0ea627b21cec50d060a0c0c24a8a4a87332fe45368cb9054e238c28a8391963211721c4cb190c221bf207eccb913e203f45ab437f948219921bbc2910d3a2b2465c43758c2a182c2ad8cb905650516050810b01c50236046814484cf2834133436f945625b45324267923e279c0e941f98e9e07e2003c267000d0db650681fd83fa279c50343678d4a1a1a149c74f14ca0a4a1b1c1ff07fa29b42e7817286af2c841404353921a0d4a1aaca6705010d4e44487df0f210a063a78280866b0e8c329854485ff))) (q (q (ReplayFast.packedGroup 6 0x49e256848a811b2b24539808d069e084458280a1040d046635a866e8063005c5368ac30062039e1fd85068063105453c8a6d0b9e0fec53b8ac3113e216c189803109b626fc4d488d111421972018c03114ea131c537403194ee10541fd8201013a29e456180a710b6139c09d8a6d0f0e28e412983b5113e0c4c4b880a3014a00042038461023207fc4a68949126a08141a0803100e2089c23380a1024e039c358849281cf2b0c30b81a304d2039c2a08a8714e601344d6887314ba1a4c456865d126d04661fd889f0626105442d8a3914da1e1c53c85cf088e0b44467845f03ea17142c388d511421ba432e84a111a204640bd861703461f3413d8666880f101c22d40dd94e61c9406e418d831a22da283c46f113d140663f8ac9154113f663f8ac919720c9a100c20114f5057e0af8a7a886f10dc53d40ad815a29ea094c12914f5100e2018a7a8487090c53d40f181e229ea17ec2fd14f5033e0678a7a82c3058453d4425884a29ea278c8a714f50fee1fd8a7a879b0f3453d437f86fe29ea1d5c3ab14f50d9e1b38a7a862f0c5c53d435386a629ea0a3c14714f506660cc8a7a8227044c53d408f811e29ea277ca3f14f502d605a8a7a807300e453d44ed8e0229ea275cb3314f5138658e8a7a89bb2c3453d44db909a29ea26ac9cf14f5133e56e8a7a899b151c53d44cb95b629ea25cc6fb14f50fc61f88a7a896f263453d4247848e29ea25ac67d14f512863438a7a89331f6c53d4497938229ea065c0cb14f512564af8a7a892720d453d4491924229ea247c5d914f50d661ac8a7a82b7056c53d410f821e29ea1bdc37b14f512364c48a7a8917266453d4489946629ea23ec87914f511ee4ad8a7a85bf0b7c53d441d883a29ea23bc7c314f511be3528a7a88d319cc53d445f90ce29ea1ecc3d914f511763dc8a7a88a71e8453d444d8f7e29ea004c00914f5112e3828a7a889313f453d4323864629ea223c71d14f511163978a7a881714f453d40f781ee29ea1fcc4b514f50fd64b38a7a87a32c9c53d43cb93f629ea1dec9df14f50eee4428a7a876b280453d43a993ca29ea1d2c6f314f50e6637a8a7a86cb220453d435d92ba29ea19cca3b14f50c4e4b48a7a85870b0c53c4311874a2b12183c0171592078c2c142e184e61e1c53683fd00de155a03cc079158d0b3e129809b01bd0b0e6f4855513f109a61ef86a88477042c08683da8443005c02e8a6e843f29b453888df14f108065028a4112ba13aa0afca710de20fec53c888902bd07c64dc834682bf29e453685ff02bd077e2fb852904f906fe48081be82ff23a40bf41db862629e20ebc76b1021057e5388a6d11fa057a0d6c1ad0eb206b40f2850d0f3229ba0dbc4ef14f506b60d68a7107f629ea0dac46102461aa20d9c10d0fa906c62f188bc835b06b448188ff0c02180c0d7c87114f506b653d88ff1206163c4b489670ea629b45288a6e82ff03843288398807f05fc01f414194f6257420c412990f629e208aca8f07a1036e005823915262fe415b8a9b18d503461938a730e4e2a2411f8b190c2205045f2400b94de002a067c1ff0159002e00b800b14f6290428887990dba29c41fa81e5090e2c9c6498c910daa094c4988a7914ee21ec2ca844914da09ac348840b11061eca056ca790b9e0e8c433407b947e29ea02dcac9018e163427381ec80a3031c03d858c806715ec10084e703ca162a005c00b14dd009e53d81e5006604a200fc93b07a1002e53b800b004e29e453d8881003e2674538852d060e1bdc53a402782861b7453b8c9319221b540138285001629ec0eb813500a2257c538405194ea131c16282f7119a29b40d88a70804f002c53d805105c229dc00b86dd1926324436a805b026a009c4af8a70804f324464986d50dba036c00b800b14ee29ec02882e100b6009c0eb8a7914ea013c5388a7b11120b8409e880d134101f653983df04b61e7c020855080a329dc028802701b6002c2e080170dba324c64886d500b629ec0eb8135009e29d44af8a7080b729e456480c714f6220412980a10af629c403b807d0f3a06c40d784ec80a329dc00586dd1926324436a805b00a229c202dc6dd14ee324c64886d505062b240d680db14f6050c08a8a790746002c1df83b5077a0cbc40780cf019a2204013801704a61b7c36c897b04b606e404d805b090e15ec3ef80ad159215ec53d81b3044d02b606882c9015a06cc53d40ad83ae0b140568a750f2602f453c888109fa13243e889c50b7a28641d241b380fa29c40d8868481a30344098824a822b2b240d68a7b02860cbc005880f050629dc013801704a61b746498c910daa25ec08a800b14ee1b746498c910daa0144538411584b606e404d85a90af6103403b81d7044e001405e81150992220453c83a303660b24162848f14e906ce2ef80d108ae04c42ea896080a329ec1fa8a7903620c4c4418a6c804f29dc53d81b302861acc1708285002e29c44b384b500161ab4013816113260fd414e8c9119261b7c36e86d50db227ec50081b514da09ac1fc805109f106d63a982690bf222a448241b394f6005c53883f500161ab4359802719261b7464886d50b1e079453b805d14da06c653c83a3022506b653b8a7b12ba002c1678a708017002c53c4131835a06c422b40d1836606dc22b40c794f6079424d803387f629c2005ca7b14ee) (ReplayFast.packedGroup 6 0x24641e583b507f629e41f884e50876136c14488d51062207c1d1844f006e059a091cbfb052e1c9c34e8a2d01a607344558122839b1d3c471884b16421b6c44b831c8337005c5398d8301760adc1598a75092a365c72a8a790aaa37a45f288e903660a441bb82dd044e11b43938623094a12a421e874f116a053442588e30b461c3436d8a07112e0b0c13b4163827a13ac09d8123103e2a246d78a2d0c4e0f7209bc45d05ba23ac3d28a89145a03647318465026e365c63582b7056633345448a2d127631fc17341378502384c03d82df062601d2099c7ef13721122097ca6f002e29e4561812f15860fec20a885a825f2b343cc411f844e0e142038bfa820b262c4c388e6813f1b1c366810702a211ea02fc01714ee226c53c8ac314de0fec24c885b03ca1e62018ca7714f22b0c0188017020a017c44d8acd0f3229ba02fca6d14ee2b0c1fd811f14f2173c22f805f00f6384c23281051cc600c400b8bf915b22b2465c82b3001633e42aa8dd31bd2395404f8c6b052e1c9c3408a2d02663604537877d0f3207945668899113a04ba099c03119f22b2465c8bf915b20acc04f8c6b052e1c9c51686811caa29b453b8ac307f6047c53c85cf03ea017c03d8e1308ca04147318017001615546e98de9013a029c5378799125a2b3466684e70d3a04ec09188e30c420a041b7821515ee14e2091cce30f4a278c0f3801b0f61027e0828031002e29dc53c809d014e2b0c04f84ad09162b343cc8a6e813f00c45618a79002e041453685cf14ee047c22f83fb14de1e6404f81e5159a09cc44c889d024504be091811918fe0a0453482a715fd048e53989b9079e04cc2b386a3026e04bc2ce411f80be01ec7098465020a398c018801717f22b645648cb90566182c67c8a7914da173c53b855507f6374c6f4809d014602940538ac31292047c45d8a751b3236041f183d509a229bc3cc84c703ca2b3466684e7113639540918c6b052e1c9c34e8a2d153a24ec3bc82810232061c2a58435049e115c1368a908247053c04f886d14921a2202fc105002e00c453c8a6d0b9e0fec53b809d014a029c0008ac3024605640a780c1095629bc3cc809f03ca2b3405a827304da099422584e309160c4c221891b095a2d5433b805f0871048e53b8ac3114a39540b18e55006233e45648cb917f22b641598c6b052e1c9c516868102461df40828017001629b453c8a770aaa0fec6e98de9014a000456183df087629bc63f8799125a29a40f28acd016a0a9c450889906260c647098753038e17e4278416394e626e40188cf9159232e45fc8ad9056631ac14b8727145a1a04091877d08ca04147318017001629e453685cf14ee15541fd8dd31bd2028c05280a700022b0c5378c7f0f3229a40f280b5054e0c4c57f8b551c260a0408c8261030e12fc225854b086a093c22b805f04da10e433b412387f629dc56180c11caa0fec53c8a6d0b9e2b0c00b81051b02047c0fa8447014a0f7c21d8d83006233e45648cb917f22b641598c6b052e1c9c516868108ca398c0058a770aaa374c6f480a7000226e45378c7f0f3224b45348acd016a0a9c666889d11320c4c3108a1116aa384c14081a314560dbc6cc82151066209429c881d0ace1f5a082ca6f006233e45648cb917f22b64159819b052e1c9c5168105199a1a7434080a714f237a46e98a770aaa005c73185110a1a0efc70983fb158603040d184c7016a2b342328e55076629b405180a502c6029c53c8de91ba629dc2aa803119f2005c73185110a1a0efc70983fb158603040828ccd0346131c05a831303ca138c56685050a160eb41d98a6d013a028c052812282c707345fc8ad905660a5c3938a2d0d3a1a041fd80c11caa29e453685cf0aaa37a44dc82010626058a100cbe505de18840fc8a2b06de366410a84db129226a448c8833104a227444c8c7f103a0bcc2b38a82839b360c0e6877d0632366417783ab17c9073656c82b314e6360c0ac835b0ada31ac149829707d9066e0538a791bd2374c53b8555006233e400b8e630a2214341df8e1307f62b0c0608105199a068c26380b5062607942718acd0a0a142c1d683b314da027405180a518d6048e0ac848b088606a4091878b02c70fc4244893702c504162888a7707f62b0c018850d01820efc7098e63002e33e453c85551ba637a405381cd0a2229dc1fd8ac30062143406084651caa0efc70985050a160ecc7318bf915b22b2465c82b30c16002c67c8a790aaa374c6f480a3014a041456180a7013a374c53c8a770aaa00c400b85110a1a142c28283bf1c260fec0608e5517f22b645648cb9056633e453685cf1bd2028c26d8949135224642768833104a237446383ab17ca0804000815913720a7c35986c10336049c349420198d60a5c3938681145a080453c8a6d0b9e0fec56189a9129200c42868511002e094c53b800113720a7c359829d07f2066c124889d113209cc40e86d7079d08066c1877d06322c8c6068a2102460b9453941059b320d240828ccd151228b41c38a9d03f228ac471869d18fe2a4a0e6cccd0347119472a8bf915b22b2465c82b3001605ec63581710346006c0e68c7f07d21ca411c8a2d01a60f120d1c4651caa2b64159814f18fe08e4393869d145a034c0fc8b2114ce238c2568543136105ee5fc8ad905660a5c3938a2d01a607e45908b3d054d)) (q (ReplayFast.packedGroup 6 0x1d5472a8cb917ca051402f823f18d61c9c2898a1501fa03640fc8a67164206cc08f408d8a1a00da003c00714dd0206393868115c9017e0a78a49002e28c44ab84a7035228ba029c489134d001e0188037076602940518ac3000e131c477851114ee0fec060809d14f2029c20a84e302760b5c00b800100ce014c07a839f04a609a439284b50201014e53987ef10ae03ec2794007806201bc01b851114ee0fec56180c1002e29e40cf83b3013a028c05280a714a2094c2858505110613b4263834d000e2b0c05380a50146027453c8a7707f600c401b851107660304441806f098e0d3400b825304d6079411b80b509c602040298a7914ee00dc5618acd046e079405280a307f600c41d9888314a2131c276826b00de005c00087ef10ae04cc171833b02ae17341ec89a9114218ec2c280f50c662aca029ca7301ea0e5c1cf86f707562112003c05d053e29cc199808d01ea0d441088709000e1c0c0ec4037806229dc04e80a700022b0c02f801714de00dc07180a7006e0294537805f002e094c01883fd07f629dc53c809d01462b0c20a80671472138c09d88ef09da014c07a84f314e5014e02986b1026629ca071ca510e621e644418a79159a139c0c4801704a613b40998a7307be253c277880505be284c22e8313029a07bc11d807501c503ee31d8841107a16f2029c39f129e0e34134403794de00c402f801707f629dc04e8ac314ea00dc029810519c62c643d288ab04d6094c07d84530006079c0f5822a820b29dc72a8a790aaa374c6f48ac9197228e44c5807b18fe13f47318cf91c26036c2328ccd0e4e1a740698a2d11c60d5a029ca7714ea12546cb8a6f159232e402f80171caa00c453c855507f6374c6f4809d014e0004561805319f229443b18799001609ac63581e5016a333418982b709c6398c63f84fd1526119409d87270d3a034c516874f021e04144718b21025e15543a784651cc629d472a8b210db60a041c08e13063a051c5aa80e4825f1b6c1408d830702384c386831d00ea29fc475828e821f37a46e98a7914ee15545378ac91972014c67c800b14ea00dc63f803100be005c3b18c6b056e2a4c27e872701a61d3c5168ccd0d3a1e6405a8979162a29446cb8e5514e6360434f8a670a9a058c36d8b190702238c505831c820b005c6718b190f4a079c07d8003045503ee53c890b0079039653f82a3050d014e01b839b14ee29d424a8d9714de017c00b8e55006229e42aa83fb1ba637a404e80a3014e0004561841505ae1064271805302b2097c093826f0886261458a86f912f215340b68c7f09fa14041a984611c260e7c09180e50006215419f822681cb36045648cb917ca039411f83e10e4e148430f8b190c4e0a4c49d89f1199a1a72029cac30832105401b8a7714ea12546cb8ac91972017c72a8a790aaa0fec6e98de9000231ac15b82b30c16043c05380370d620fec537805f14f210542718ac3083229d400b803114ee02740008b1512f204ec029872508d21134135813d055615740ce803c80a7017c04e8a6f15920fec53c841509c6029c53a8037027611947318c7f158610644bc86f9020a270c00b83df0d6200c43aa8e5514ee374c0008be50366014c5648cb918d60adc1598be505221c9c53a803700be31fc28984651cc62c541fd8415020a270c53c803b002e0f7c3058a7715860b5c1e583b500621d5472a85551ba637a405282630eca23a42a282fd087628545fd80fd02d2036459082811c26100c4dd405384d6014c0a888eb0455014e20c84cf17f632e463582b705660a44393851314ea29e401d860b05ae0f2c1da84950aaa0fec6f481390d8a1b2c01e89fd01ae1b4402984fb135203640b485cd164204f414080fb0622384a087ca731b0215340878be505221c9c30f86270d3e041458a86f912f231fc731846502c60d4c2898b1909f6384c50a89f106a9048e392892307fe09f2087ca7312f219fc2b2403794de0fec0528ac3006e048c087849f113e061c4bb410f813a017c09784e7024609bc01b8a771586043a0b1ca7314ee125400b83fb014a2b0c48e89db09f104de45089a8821f29cc20a83cb076a29d41fd8a7900760c7c39e869f137204dc2e6810f0ac2249421b8851059504de5398a79135218ec1d1847f0f060642091c03714ea28e4091805f013a29bc09784e7014e00dc561813b07f6227c1898a7514f200ec51c8a7707960ed400b8e550062374c05283df024e31ac27986b11b0602ec09b8ac919720adc15983fb113e0c4c51c8d9714ea29e42aa8de9100a0b5470983c70b9a1c940ff89a911922f94450881f052219746d7872712962d6c31380fd07b904de22489f7020e0ca416e83310476013405083ef099e027c13580d7135210342e684c300e2224c1b586d10d05048e2798a72806f29dc09784e714ea29bc5648cb900be005c72a803114f215546e98de9013a0294053800119f229443b1873118d6062466682b706ea0acc0998a731b060f7c09b805f002e29d45378031159229443b18731031204cc5398d8301760f7c65c8c6b056e0acc666879904a633e409784e71b2e395453c8a770aaa374c6f4809d014a029c0088001158620244028e13078e07fc200891902c629d440283c703fe24640998a731196384c15b82b303ca139c72a8a790aaa37a41e883390336048c40283c703fe) (ReplayFast.packedGroup 6 0x29c2024c033008a089c0a5832f029e1ac453b8017032a064c21f82b5019604cc4dc839b0092097c1ef82a904310126024816f050a19b43c783e1068d032e0c9819514e6290c03e4049854a02640b6827e808b052c0a7801704be0114024814b0d6228e4226876b019604cc1cd8171024a29c42498a6c8197005c022801b0032052c12f803314e612b41ef807d050a026c56b84d514d9012602481710d6204cc1cd81590d6204cc1cd831307ea005c2fb83c90f1e06dc538825f0f0e172409284d7019604b20acca6d04d614aa024ca7302b212b41ef8049043305cc0b7414b947229dc2488a7107f6126a03eca73009605640a7825f02de052c409822704fe24ac211807c842729dc53c8de90aaa07e2027c04f080629c20ddc7b30375077e00580a481b301342b48ac0806700cc027840314e100ce0198c6b03be2fec63f8a69056e0a5c3d68213159232e439382190f4a133472a8a390c16211c7098de90016029450a8ccd01b2057c0f4884b0412225c36d8b211ba508660ef8a6d07fa005c085810114dd084e0ef8a750dee29ba106ca7715c21f1c4e841df94ee29e442f8ac914721ac41458a71082a0fec20c89710fb223f401c8313099e086c3b287430e8e1044187403994e21e1c01c417f94ee28e41ae889b081100ce5648a71197200cc5fd8ad9056618245368a79041a36043d28a7710be29cc109837f14723334544861f014e05fc7098e551bd2211c5378c7f0826077a019ca7914ee005c51c885f1592028412f8213029e29c43c383fb0072086c0194213882a29c20f3ca7d03cd083600b804b04be0f7c27b420b94a62992103c5550e0d081657f8b3483f731ac15b8239047e2a4c0fd8bfa83bb247c0ee420194ea028404d88ed04fd07f663f8a77047e03745f241fb883604d20d9c949079206ca0fac3970422254a0f7c1fb0d862cd20f5c14315f9079e386824c83bf1bdc3d28a751b2e188c4f8854d12760a4c6e941c582e229b43378a7103ca29e42e7844b038a02b422f86a30dae076644c81cd913a29720e2ca7103fe252453a867105ee06e400383c28367077c53640b5923e02d20d4cc6b15e9051e63582910a26051a0cfc425053d066e0cd872716a20a4a0cec0170a221e620cdc68101021534313417f87ea0c4c3ef804e82bf297c0058a1081ff268c514899f146d038e53c88d9143a26a2027ca7114ee067453c841507f60d9442d83b509ce291c24d832f041625c40bf86b1009e053423186510fd2073c539810709ba243423b859b0b6608bc1068901150a0e9a027ca7114ee067400b815f01c629d41fe8a79082a291c1fd836504a6216c273849b07ea0cbc105804f0c0a244448688a901fe29cc19587f505d20f6c2ac839b0889013e5388a77033a005c0af80e314ea0ff453c841507f60d9442d8a47009e29e45238a7107f6105453b849b06260d9442d8113038e228439a404f94de131c037826b03360c2c456810d073e0e0c3fa853b009e1a4c0d7856114e5067653c8a4707f6105424d831306ca216c47b81030e6a1734450845e833709ac53a806f098e0c2c086839f070614ec460812b043105fe53780e314ea019c53b416994da2fec3aa816881c729e4071841514e1038e0ce839d14e2038c3588a47100a005c1298939073a24143028a7100760b5c20c8b0b06260fd40bf8a47066e29da0bfca7314ee066c1c6890712e224a40bf89f712020faa0ceca4714ee139c4788a70833729c420a87f5115229da0b9c09b01bd059e2aa8a7882c71d9423f41478d3a0ac2028c129159201420a2c85f12920c5a04ac013012905061678a6a8273243448b412f82e629c2093c26914d5034663f80d082470fec0e2407980f229aa05ec9b3017903c60788a78823f2b24109410f8cb60e82082c1b314d5040e1fd84f081ff051453540fd81fe29ba07dc25301d100fe182803e81c728e40a040d38a0a10b205ac25114f1029e1fd889e813f07f4114409d959203f2046c26704e9017e1b68228807b0dd453840378ca2062c09d4031959232e4159832715d631f2003c031007a02340038a75006e144453b8a7900022b0c1e6809f18d6028a018c4fd007a002c67c80370a22001c53a8a79158602347318a7707f603040cf84651caa32e41df8e130aaa374c6f480010e4e28b406981f914ce2c84153803117ca027c635805317f631fc5344031800e374c5338037007a14142858ac314f200c42888a7707f603041d6809d014e02d4635805f024e29bc63f8acd15d102d663f851281470a5c1488bfb17ca014e5698052813f29dc5618a7900620274053812714de2b3450d403d94ee29e401b8511033e32e41fd8ac30182005c051815918d60adc1598a731b0602ec37c800714ea023401884951b2e39541df8e13075a15546e98de9013a029c000800b04a608f411a80b507f6030453c841509c604ec35882d7113e005c392844d096a1dac13e82d5055613842ae803d00e22b8c04f40b597ca0514148846d0e4e189c149893b014a31fc28940a59972040a051c0370a2229dc1fd8ac30182027453c819f0062001c53a80a7082a138c09d86b105ae1be444f808d002e0efc70983ad0aaa374c6f480a3000226e43f7829f14de31fc27e85010736002c13582530a1614140528725089a12d4091827d0556049c33f803c814b10547318465002e)))) (q (q (ReplayFast.packedGroup 6 0x4c00a80070606013c01f85f110ee29d453c849503fe0664053898712fe03b453883fb020a216c1da803b12e21cf428683b7010e192c3b286d10bb605dc48940ed863e1fb42d689410b65021e0828a7107f6216c4b883b508fd00fe486811a801f005c53983b70d26247432a8712800b005c53b8145073e29bc00b806904d6021c5398005031e00440078283001a29c409a81f3007e29440c1804d14f2125425f89b905c6055c0cc810514e20fec0d781cb0d620f643a58196810f005c0c7861d01de03b4043804f0a1a1012043c01704a6049421a88190a22140c043849f055e009a0a2ca7914de29dc0a2801705ea29cc034826b0022003c141800d020a29c41fd812d092a1f1425f87c707f2107c1828a510306134c16687ef009a041c0e5897100761cf4349815b02c6065a0a2ca7500ce2942096c10514e20fec0964135802e079420a818c825b136c1b94027820a29c41fd80270fda255a094c01705ea249a092c50904e210d2082c12914ed01160bf804481fb28e4189849a81f707c453940f389be0972074c37b17c9033e29b80cb84aa08541b7811681631fcc53d408d927637a404680b0817b243c5a140b19bd202c205acb2b14d502ae53a8d99015502c642386da815729cc6c18914814b23d43bc408d99720a9c386808d057602d204eccb9123e0b6c0e9408395b20acc3938a89072205d203ec20714f101965648cb9028d017e65c817d01fa1c34169805e809302c41a54047806628e453b885f003e29d4174817f082a0fec585841909c60fd41898651057a0ff41b18a6d091e033a00fc4cd008a31ac72a8a770aaa2b2465c8a39009e384c0198de9008e019424686690a9a31fc051832f03f6032c092801f0066089c02480cb14ee217c02286b11b06056c09989b9138a270c05e807d1b2e02ac40d883d04fe16f414680e880fb29dc0228d83006631fc0fd8a39159232e4635848d0146153415b82b30c162fec534807d0c4e077c1c3407d94e22b240228a7710be28e46c18cb918d61234051803318fe07ec11380491b0201f422b82c9013a013c00b854d137237a406585550d6239547098415092a138c09a8aa302a2075c5f2816914fa0a4c6e9401f817a02ec5fd862714d2020c49880a5003d01960198047044e133453b885f147229c45858049024a03cc4f4812c808f005c023800314ee217c1ef8a3914e22c2c24a810514da0194086809b01f5041653883fb082a23f40a2406587f60414164814300ca04de3cf82a9000e16e2041c033044e0494041412d94ee217c0968bfb09b629c2096c04518d60a5c096841514e104b65648cb9008a31ac15b82b30e4e032c6c18a73017629dc42f8a3909c60274328877d010503ce00b8d83017629dc42f803302ae054c2518a710196189c24b80f30592020c082ca6d021a0184135837281e729dc42f8a3908320c4c16b83b514da00ec3588017082a29cc1ef80f3025a041408680610ed6113413587250ec2130c16a8783102a27dc2a2412d9b0602ec01984a30c4e020a092c033044e01240658a7710be011451c80ab04fe0a340a98457024a365c53b885f0d62056c09989b9138a270c40d80e90f450496539865109ce0b5c53840e991b223540df40bd947219a453b848d10be11bc1e4878f036e12842e5813710b501f651c8d83159232e40228c6b14ee12340518c7f0a9a26e46c08de90066089c06585550d6239540278e13002e01f45388415092a138c09a8aa302a2075c5f2816914fa0a4c6e940ab94ee217c06586b11472365c1628a7108ae105416b803b12e2055c20383b514da03d453981330fde176c40d883d0c7616f2041ca39159232e40228c6b00661ac413f808307ea028c6f48a390066128c53b885f0aaa0124065804518d60adc5648e55009e384c6e982931276002c03e84570592027463f8a92814729dc42f82b7056629c40518726813b002c0528a7109b62fec0d4407d80162b240ab849717f60a5c0528c7f14d101265388a7907f629dc51c841509360c4c02486b1073604cc5398d830176131c6cb804518d63954019855510be138c16b8651094609fc31380bd09920b542e68ac919720adc1598be505221c9c51c804f1c2629dc00b8de91352228425c8dd312962d6c149809d12750126358839b026629cc51c8a770092041c33184c906260b54538872514f10126358839b026629cc55c84c5097628e4019892b04fe05343f483d309ce136426f870900920dec5384049898a12ec3588a3914ee005c536826b00e60fdc185807114e210541fd84090b1611341dd84e0808b1ac451c8033002e097c0a7814b065e0114113804901560e6c25d84c502660c04539807d0882012c1ef82850136136426f84d5143e03a2055c14b009200cc0228227065e032c055814b009200cc0228227065e053c51c8a7702a609fc53880b9082a048409481cf0b1502ae22b8a7914e2053c51c841508d2138c536817101561f82024c04502960c4c1fa86b1159232e472a8a3914ee2f94024812d095a06941808a731b021a7c1cd8c7f019604940ab8a7102ce374c4fe85330566182c11f87270c3e333434e89f10efa28e40278e13002e29e46f484970632145c0af412d80660114113814b065e053c51c8a770882139c53c885f05ae29c2092c7cf0386070453c8a6d04e601c40d940cb87f6) (q (ReplayFast.packedGroup 6 0xff4174812700a2105c20e80710f1e040c04b406b89be12a40694065802e007c53a83e714e20ff442c800704b601940354095872a0df2039c01714e2001c1768958803f007c5374065802e0f7c12980a109ee010408f406183620e04104404594e20fec53c8495011a173444c889d1569007e00b8a7114ee04140308511003e29cc1fd89b900ca1acc02e81e50dfe06bc0228be5085622740464045802e0014030851114ee019402e80c707ea29c41fd810503ca1bfc00f8d8114e614045648cb9199a034430f804519f228b43be8c7f079a1a7c4528e550a9a002c013851716520a9c4ea8073109e1f5c29c8537013a077453c8de900fa15541c08dd30412027c14d4073802e018428880650d6629c41fd810500ba07940d786ff003e29cc3f78a770c7601ca046c10514e20fec039cb6714f1009e1da86b314e20fec08281af12e21ab46c08a730a022b2465c8ccd01a2187c516877d079a1a7463f89b90d3e229472a87ef001611f42e48dd31c2601cc31d86931c021b0463580270a260c641028a111bd6212c1f282090fae225c29c80ce80e729c41fd885110a62d0c2eb84ff12a20892032c01f1b0229cc0028501159232e453b8ccd01a2187c0228cf9145a1df4538810500c21444452846518fe398c4dc869f1caa1fbc1fd813313ee12dc28c89c506260234039806514e207941fc8a1b18d62d7a032c6ff00ca29cc4dc87ef020a29c41fd805508562084413889d0b79019605a847d1ba6384c032407380c2144400f8a71000a29dc1e6804519f2002c5648cb9054e3334508853900e502365388ce319ca1d040464073803e360453980050a022b2465c8a77199a034430f804519f228b43be854d13aa14dc0ee80610a2229c408288a51caa374c04f80cb070208240d8819f0939011600f8a73000a14046c08ac9197229dc66680d10c3e29c408280610a22229423283cd0d3a31fc7318e550fde002c02780450d6213747098c6b1ba601cc5ab877d00c902365398a710aa6147c1c44061803e36040028a77159232e40058ccd14e201840228a390d6231ac1e68c7f0a02034434e861f00e62d5c3be8ccd00162b2465c8a7100c2001451c86b1008a31ac00f8a7318fe01cc53b83cd0d3a03445ab817f08ca374c7318e55009e384c3f7806509b901ce534851301d22fea032c10514e21094533821280c3005c135801f1b02001453b8105159232e41298a7107f6333467c82450ec6079442d889b18fe14040688e5501b61344516869d0efa018400b801f1b0233e453980050ec614042688ac9197229dc66680d1145a1df42438a7107f604141358253048a079442d889b0d2206140c4867918fe036c72a869f0f66001c0008c6b009615343f7800b00f6243426580b107120c4c50882a708fa14e44ea853703ba374c04f80cb070208240d8849d05ee0ff408082c1073d018670980271ba62bfc0f7884b063a01f444b402794e626e46668a7111c6019458c861114c1007e00b826b004e00141788a79003e005c1ef8a77020a094c53883fb05da001c54b804f00f6035412288eb01c21fb4589401f803e1dfa025c01704a607840c0824a804f29e46e9801714ee00142888ac914e204144528073011a014c5fd8de908ca398c0238cf90aaa0f7c7098e551972094c66680270f4a13dc306804b18d60adc1598a89145a0e1c37b82971b2e2d1c34e8b6b03f1009e00b8a7105e2050c1ef826b04a6009c00d810d00c20c34096809b059219e409b825a804f128c046800514e229dc0828511114a01cc5648de908ca398c0238cf90aaa384c72a8cb90016333413f822701ea0abc6cb8027000a29dc08384ad18d6025466682b7007a365c0828a710aaa229472a8ac91972002c1fa83ab01462fec5168297070e2d1c34e829314fa2bd414c4095818e088428c4027804e24ac110803115d60cbc28c89b91b0631fc05d8a930c4e1a744aa85a303f1014e0828a71011e014a046c017000a29c453b81050a2222940398ac91bd2011c67c85550a160f7c2828e131caa32e41298ccd17ca23ac07081b50a66128c13f82b301ea365c046832f07ea02e463582910146103c5168dd3052629f463f8064811b005c039851114e22b24082800514ee2294475825307be038413f80f51b2e32e45f285330566128c6f484651cc6011c67c8e131caa002c66680c70442286c28c8c6b18fe26e414883770a2601946c18955081e2d5c0f340879ba60a4a039c017159200145388a77020a14444528e550eaa32e4129800b199a013c4028cf90286021c1108031045a286c0c28c6b07820ec428283bf0a1629e46f48555127203545f288eb01c206d4148827f12aa03d41578a2d1b2e103c63f80b100ca28440f48073065e19e424084cb07ae02541968d83022203ac1b4870d011a22d45fd82a30702374c58d809f0412178c1c74073802e0abc0828ac904a629c41fd89570542129412d809b07ae2aa418d857b00e60b2405f40d594f224e4402810514e22d7406a85ef0f1d021e5388a77020a14441fd87ed002e1444063831307ea094c1e082f1077e06e41508a79073e01d4093403f802e0fcc0794013802e2b2412981f4800b00140098a6e80770c9418a4013802e29c4286812914a2001c02781aa800b005c0028a77020a094c53883fb14e61434537818704d6249c39b88c5048e) (ReplayFast.packedGroup 6 0xfec02580171b2e2b245288cf9000629c40828015114a053472a8005199a32e4455860d051a0fec0008051000a00545388105114a015400880011592294467c80030032007423c8e55199a32e4455860d00160fec11b8171031200c45758c6b1ba62a245168309168e006c1cd8c7f1cc62a4c23181530cf21a7422b88e314f237a4164803716421554271874f0db6136c10983a50702384c03a80e50411015600b8a71000e000c0a6801d003204141fd87990e6212bc0f287ed0312216c273846302a608ac3f48099020e132422b4051845a07943f6885b09ce118c0a98aa3088204ec0e78a731b021a7c1e681070132374c09087ef0a9a13440bc869d08ae2f943138c7f01a227c447184c9004e2ca45338863040a14e408b849d00c1012e3d9822d0d2225840f287ed0a0a0bc4034885b09ce118c220813b09ea07540e484b109660afc15c404394f210dc1d18561011a1e3a017c2c7084204c2014c01714e207ac0038154803f017c6f9400f94e626e4007401b80060a7c53982a90002053400e8019020a29c4231822b01fe139c4048160802b005c0028003003a0064082825314e20fec2888a3900f6114c0cc8737090e07940c281890f66216c00a807309ce226c5398133029a0e6c23181530cf208ac22b818a800b005c53a80050a2228e403d8199090e00543d9400594ea0ff40018021003a041453883fb114a131c00d86e1000a07940f187ed10b6139c4418651016e022c09d4005802e001467c8ccd159232e400188ab0c1a29d45388105114a131c00d8bfb15b20acc5448a2d06122a745288dd30032007423c814d1caa01bc1fe8d990042094c3cc8a1b045a14142858c6b14f237a414b85550e9e1a744718a2b00fa0e0473182091106084c53f87b31c2637cc142809b07820ec4081870f0af602bc1a28713137208441b086928037005c0028a7500de09ac001801b03ca08b400f818101360bdc3d982c71199007e00b8ac904a615ec04480850379006e53c800314e20414452814d07f6216c24d84e3065e1944231815308ae073c1648459088e2264450863501f61282002cac9000629c408288a5029a39546cc8a75199a32e4455860d051a0fec0278415014e03f41218e131ba60cbc27384c708c6054c328806708ae073c6c08a791bd20b2406e85550f362f942e8853305662a2430f8627052624ec4f881fd0d39000e00b8a7107f629dc002801f14ea00a4537826b00de012c1fe801b098e0e7c084840d0006005c5378a7114ee041401485110286007c0258a7507fa01bc00d839f020209ac0848a791106103426383fb03ca078c0638acd03720bdc1fa8283119a04f416484eb090a18d445087ea8007000c20a823d00660b8413f854b005d000e00b8cf914ee29bc0028a71020a00a428888a5003e012c5398a7507fa01bc00d839f020229e42aa8de9110626e46c08e551b322b2465c8253199a00c4116805d0c1206143d980f709a2010c142809b13fe128c13f813d084e000c06687fd03ee1f5c5aa8a891c2628b449d8dd30525006e00b801b14e629d42638143058a26e446083430256238402a8693009a005c1298201075e037a025c04b14de007c53a83fd05d20af2025c01714de007c53a82eb0087005c0858ac90142007c53a8a6f00de09ac12983fd021201dc2bd8883037101060b9825a807f005c0828a7107f60cbc33c809b00b500a6014826b14dd00a600280430066007c53a803f005229cc02087f9002a04ac1fe8a6f11de1ecc02582c50239010e00b801f14ea01040148a730ff200fc00a804304d629ba021c4350efe06145374041805229cc4dc80170086028402040438082005c00f8a7514de00fc0148a73000a29dc082825314e200cc08580d90bba1a442138a790b421ecc566889d002a044c37b4041802e29bc12980410d2229bc01f87b3003e220a020ca6f04d6012c00f8a7500de00fc0278a390d62005426483fd05ee1ecc460811c802b29c400a8007008500fe00b81e304a600fc2298a6e807f005c53c801f14ea0ff4564809b03c60a140148a73000a29dc082825314e20fec01f8cf9082a00cc05380fd09c606bc1fa8937060e080c35b81511372158426e887d0d260e6c3a5874d08e619ec0388165070629bc16481010f36112c07c403f802e33345648cb900821a740028a7114ee04144528e5514f215546f481e30052360400f8d9904a600fc471829500a2005c0f1825914dd014663582b7056625540408a2d127629bc2ee804f1c26021a020c01703c6010412c8a6e8083005c1298a7118d60a5c1488a6f17f62f9423485dc807f00145388a77020a229472a8a790aaa37a40148a73003e36645648cb907f600fc02784150066384c27184a31ba60c1c0cd8c6b056e0aca01fc017090e29ba014c017003e29d44a7804f0052121c5374029805229e2015c06b002d00a600b8a71003e29d44a7807b07f600a40f281e109c60192014c017003e29d44a7804f04a6090401f8041005600a41fe83df082e13dc1cb403f802e2b2400f8a75129e013c129824504e229c41208a7711ca19e401f8acb08ea216440b800704b6052403f8a4908aa0de404a84e8807f005c538801f14ea253c027867904a60914138803f002601440a4825b000e0552028c017003e29dc53888e5044201ec53a810504a60fec2a1839f00c6))) (q (q (ReplayFast.packedGroup 6 0x29dc46a800314da252453885cf07f60414000885b076a25c45a1800908d6112c19a4011800229dc0018a6d020a29c41fd807b100a071c1ac85fd035d000600b800d14ee000c536810504a629c41fd81e5074a0e6453c85cf0002023c071894905aa26a41fc88d514de114c19d89f71ba60044709810f0ea61d4405e87928023005c538800314da000404783f90506003453b8e6314f215546f4841519f207946668105159232e4129800b08a6229472a84650022005c538841519f233340018bf915b200f45648cb914da00041d2839914f2173c00683fb14ee041412981e508a622941068be5010628b418482d5011e0cec4fb8e5501c6136c2aa8de9107a067c2c889a314e6360c4db80290efa19643b68b23063100460bd8c6b007e068a000c017001a29dc53c85551bd229c420a8cf903ca2b2465c800317f22b641598a6d04a629d46cc800114e6360c1ad856d00223954537845318fe08e44aa8a2d1276005449e8e131ba60a4a00ac017001a29dc53c800314da29c42e783fb11920b2453a800114e615b46cc835b1b06105467c8ac919722fe456c82b318fe08e44aa8a2d1276079453787990a16004412984530056395417485551bd200a404d8dd30af608441a483b91c260a4a008ca71082a079453b810507f603040ce8a6e8003005c53a800105d229c420a81e514ee000c5fc8ac904a600ac0088323059229bc63f879908a6131c01482390a16026c00a857b1c2608441dc8348802329c41cc833b14e210540f28011033a29ba008c00d14f2000c5368a7714e20e945aa8e13073224dc4dc8449073600445378015802e33345648cb90d3a00345388a77020a229472a8001005629d42b682e91b3229e42aa800314da173c6f4841519f207945fc8ad90566094c1fd87990052142c04d857b04220e2c46b88dd1ba6066c47189e3058a1184172400194de005c006800107ea29e40018a6d14ee29c41d283a916aa384c1ae8e551b02366453a85551bd2105467c81e5159232e45fc8ad9056633343cc85050a16004434e8955145a24ec0408015002e2b2412988ab043a045200ac8e30632374a008c00317f22b640058c7f1525003e6cc8a75159232e40018bf915b20acc666869d12aa0292000c00f000229bc00b8a7107320e94006893703ca094c22986bc801f005c5388399074a24dc53a8a79082a079453b800314da041412983fb001e265c03d82ff121a2d5416481a714de1e64263814307720f041d889b906821684036804d0081003e00b8a71082a07947098015002e003c6c08a7107320e9400689371b3229d40018a6d14f2173c6f4841519f2079453b8ac919722fe456c82b3020a094c1fd85110a0a142c40384e714de31fc26382390d7a26e404087af06461d6c12482650032005c5648cb900062fe456c82b3047225545168a7114ee041445284651cc63954129800b0136160c2bd8c6b00b229a4008401984b60bdc036888b10d601342cc88990b4100563cc8a6e80230a9c0f3400f828629ba006c00f001a29dc00c801514dd00360018a6d14e2143408c83fb14f2173c007800d002204d40c88305020a259400d8a6f001e005453b401b94ee006c07883cf074629d422c84c1165d006e5388a79000629b42868119001a004409a840b02ae0fec2e78191020a29dc07883cf074629d409f8459097a0de4164837d08a209e41ca80c5019213a200cc017000629b453882530a1a04641fd8a790b9e0034008813503220c140c78105159229dc07883cf074629d422c80250592107c25e840700ae21ac234842f0866089c0118078802b0c140c7850d128a29cc538800d002204d40018a6d14f2173c2868119020a0fec2b3801503fe117c35181d910b50056539856714e200340088135060a000c5368a790b9e143408c810507f604e400a850d060a29cc09c856714e20034008813514f2000c536810507f6252453a84c100da21ac1a2885b08b221d40e6401588be1a8c0e6885a801f005c0018a6d14e229e42868119020a0fec007804f035a24f410f81e50f3229ba007c00f14f200545378017097a0bec0018a6d14e2173c286811907f6061c24389a5090610a400382c705f2152c166843108ad005600b800f000629b45388a790a1a04640828a75063e29bc0c38487134a120c21480070059003e53c800314da29c42868119020a0fec20a8497001e29dc0338a6e801f29d44a4808f043e1d7c2fd85f702d6269a001ca77000629ba002c017020a29c400384210059000e001828d020a29c40028015114a053400780a704860cbc273846315461104539869f020e1fbc021400f801e131c037826b0006006400b806f1592000c135825303c6026c2bd8089010a06f200cc46302a608cc0dd802f0379003e00b8ac914a233e40018a71020a0054452814d000a333465c88ab0c1a008400c828d04a60fec6cb801b050a078c04d8487143600c42bd8203015e29e424a85050a16374c6358a890126083c02c84e709c628b42c483a506122d1c19783f50f1e0b5400783df003a360c00f82b513720edc190863f1246050200fc957094a00ea00ec01714f215546f4874f020a29c44528e5500060a343aa8ac907f6333449d8a65052601f4709838103b6035410488a317ca29fc5fd894b003d006e00b8a51000629c40828015114a0534135802104a6) (ReplayFast.packedGroup 5 0x2fe456c82b3199a00f45368c6b052e255430f800b19f21e1c01c86b101fa029c267812f1cc606844a68465141e189c140400b80062fe46358297001a29dc53c85551bd229c41fd81050002216c44d8e55159232e456c82b301021d3c425831c800f005c0028a7514e20fec082800110b629dc5648cb900062fe456c82b304a6001c288807b1472114c2438cf903c2002c0e2800918d6004414b80808023000453c800d14ee29c41fd810510b6226c003807b1c2639546f485550e9e212c288807d112e0c72005c01700e62bf2004c01704a6114c0f08a3919f21444243807b000a29c41fd81050002216c53b800317f236040e282d9001d001e0028a79001a29dc53883fb020a000442d889b1caa33340018bf915b200f4536858f1cc60fd41898465001600441c38a9d002629e40028a75002229dc53883fb020a00046cc800314da02ac4dc8007000629b45388a790b9e0fec082800110b629dc3c6894d08961664056889d11321b5c351881c800f001c00a80091b020b2467c893b0f36123c01a401594f2001453a8011000204142638a7107f6163c1978d99000629b40558009000e33e46c0848f080e24ec23185488027084c70981130ea622640e34011802e29c4000800b000629b45648cb9199a28b467c848f08d22f9463f82ac80172b2465c800317f22b64159800b0e4e31fc5494009800a29d40018bf915b2002c05580071b02003c63f8a92800f005c0068a7714e20fec082800110b6226c53c89b9098e163c1fa832f000629b42e783b509ce2b2412983df008e00ac014865105d20a140f1809b090e0cec10187130a16112404880130446035c1c54005802e003453b8a790aaa000c5368a710b9e37a41fd81050002216c44d8e55076a25c45648cb917f22b641598ccd007a023c26d89a91cc6226445084650022384c0028a7107f60034082800110b6000c536857710121acc00489f7077a146a002c01504ae26bc4e18019002e29e453883fb020a000442d8a77000629b42e789a911322284008814309b6144451c8487000a04ac41987ef095e11c40038379078e096c3d9837d0f4e10d419e80b304da0dc2002c017001a28e4288848714e20fec082800110b60ef400a89c314ee000c53689af14f2173c4d48899114200444a4808f0a360cec14e866f079e001402285750d4607ac0ae40198462274c2c781af00a60d9c1428be519f2020c5168309003629dc53c85551bd220cc3f78d97168e360c00c401b934631fc013823903a200a42078b2103f1006649d8292802b29e453b810514e20fec0018a6d0b9e26a446a89490002216c1da8971168600242ba83ce8013)) (q (ReplayFast.packedGroup 4 0xfec082800110b6139c0018a6d04a62b2453c85cf000a29d4003812b001600240058007000a29d453c800d14ee29c41fd81050002216c273800317f2011c67c80110ece0c4c0148285060e24dc6358d83052e003a008c01714e200340238010801329cc6c080090ffa163c0d78123065e2f94263801319f200cc3c3803901ce0d9c3ff835f114211641648407042e0122009c017159232e4666800317f229b40418d9914ea003c5168175127620bc316820a8017005c0028a7514f20034538800b008e00440058007000a366453a800d14ee29e42aa8de914e20fec082800110b6226c72a85110ece398c189846500520a1444389371c260d6c0fc4011890e00a2005c017001a29dc03e8007000a366453a8a790aaa000c5368a710b9e37a41fd81050002216c44d8e55076a25c46668bf915b200f45648cb914e636043fe87f91c26225c00585110ece048c104898317ca0e4c2c880830e9e187c3138dad1b5e18f4507886f01862d0c2eb400b802e001c53987f91c261fdc3fe8d81000a29e453b8a7107f60414000885b09ce000c0058011060e07840e24011802e29c41fd81050002216c273800314da2b243cc81ed014e02a41b3400b801a29dc03e88971b3229d453c85551bd229c41fd81050002216c44d8e55076a25c45648cb90006) (ReplayFast.packedGroup 0 0xdd314de005c0068a7714e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840000000000000600000000000000400a0085000000860000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840000000000000600000000000000400a0085000000860000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840000000000000600000000000000400a0085000000860000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 54, 59, 84, 86, 91, 101, 103, 114, 173, 174, 230, 235] 0x840000000000000600000000000000400a0085000000860000004000000 hsat ?_ (by rfl)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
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
    exact (j9.mp hpred)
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
