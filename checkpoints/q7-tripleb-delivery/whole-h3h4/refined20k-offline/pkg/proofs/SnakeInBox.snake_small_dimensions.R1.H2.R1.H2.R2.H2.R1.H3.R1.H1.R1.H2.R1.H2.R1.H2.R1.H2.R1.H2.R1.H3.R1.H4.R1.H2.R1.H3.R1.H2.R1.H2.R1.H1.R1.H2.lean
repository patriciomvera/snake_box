import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1722dc54839)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239471865)) (.fork (leaf 0x15623445883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c234467891)) (.fork (leaf 0x1d21a433865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x15222414809)) (.fork (leaf 0x1ca29451825) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1aa334648c5)) (.fork (leaf 0xbe16c2b84f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16e27c4c897) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61cc31833) (leaf 0x13583a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1be33c4f88f)) (leaf 0x1622bc568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17a2d45689d)) (.fork (leaf 0x1b61742d853) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1da3345686d)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba3544a855)) (.fork (leaf 0xfa1b43584d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1622b41882d)) (.fork (leaf 0x1da2f4568ab) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x19a32c6284d)) (.fork (leaf 0x1ca1d434865) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023f478881)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021e434839) (leaf 0x139842))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb5563234)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xc21642b849) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19a2b44680d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d21a432829) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x4207c0e81b)) (.fork (leaf 0x15229c52889) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1131c7)) (.fork (leaf 0xe619c32863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1161f7)) (.fork (leaf 0x1b22e44c889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b634c4d85b)) (.fork (leaf 0xf21dc2b837) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1da394668c5)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ba1742d84d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e634c59873)) (.fork (leaf 0x1aa2644a893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee35c63897)) (.fork (leaf 0xde1ac2782f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1de33c6584f)) (.fork (leaf 0xee1bc34867) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x6a054)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x20220438841) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11d80a)) (leaf 0x1ee2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2ec5989b)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x120890))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x19a2744688b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d21a433829) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x7a0d40e815)) (.fork (leaf 0x1131a5) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x10f1c5)) (.fork (leaf 0x1be17c2b81f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13225c4a889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be3746d89b)) (.fork (leaf 0xf21d42a835) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1622bc568ab)) (leaf 0x1822c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1b61ec2d853) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x114a27)) (.fork (leaf 0x12e25449883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21bc3582f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xbe15c27847)) (.fork (leaf 0x17a2b45288d) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ca19422825) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x85)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021f43d86d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xea15429815) (leaf 0xb956b236)) (leaf 0x17e2e45b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc21642a849) (leaf 0xd159b244))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19e2444788b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e636c69893)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x131832))) (.fork (.fork (leaf 0xd214424809) (leaf 0xea1941a825)) (.fork (leaf 0x15e2b45588b) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19e334658c3)) (.fork (leaf 0xd619c31823) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023f4768bd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xb155b2b4)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1a632c61883)) (.fork (leaf 0x1ba1742a81d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x110619268))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xde1ac33863)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x398370680ce18823026) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c629c51883) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1e6394718c3)) (.fork (leaf 0x13224444809) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x11e88c)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1722d44c839)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc758730c))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233464851)) (.fork (leaf 0xf21a433849) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x10c145) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1aa33462845)) (.fork (leaf 0xbe16c2781f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1101d9)) (.fork (leaf 0x1ea1d439865) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x17a2ec4e89b)) (leaf 0x1622bc56831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x10e1bd)) (.fork (leaf 0xf617c2d81b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1a224446889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21b43282d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x20230440841)) (.fork (leaf 0x17a2c45688d) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1da3346284d)) (.fork (leaf 0x1ca1d436865) (leaf 0x12b826))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023c470881)) (.fork (leaf 0x13a26c4681d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11b806)) (leaf 0x17a2d44a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b21642b849) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239464869)) (.fork (leaf 0x11218d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b635c69893)) (.fork (leaf 0xf61bc3584b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xa212422809) (leaf 0x14227c1081f)) (.fork (leaf 0x1722c454889) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1a232462889)) (.fork (leaf 0xd619431843) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1dc33857) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e62dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xc21742681d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1aa25449815) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1b23542c855)) (.fork (leaf 0x1de2fc588af) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde19c23827) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2102202402803004)) (.fork (leaf 0x1822844f899) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x2023846f8d9)) (.fork (leaf 0x18622c41803) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc05792f0)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1762cc4d83b)) (.fork (leaf 0xb215c2a849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19a2744888d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21a432849) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1021842c821) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1722644a889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1ea1d432855) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1e22c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17e2ec5789f)) (.fork (leaf 0xc21742d81d) (leaf 0x12581a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1a626c49883) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ee3646b897)) (.fork (leaf 0xde1ac3384f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x5702e)) (.fork (leaf 0x14227c4d81f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021fc3783f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xbc5712e0)) (leaf 0x1ee2fc5b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2ec5689d)) (.fork (leaf 0xf21642a819) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1da394668ad)) (.fork (leaf 0x15e27c4788b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1b435865) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x620bc1682b)) (.fork (leaf 0x1762bc558a3) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1a432845) (leaf 0x12a824))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021e43b859) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xb355f2bc)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ca324628c3)) (.fork (leaf 0xc217c2d81f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x115195) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61dc39863) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2023f44087d)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1a233c66891)) (.fork (leaf 0xe21a433865) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x14620c11803)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1111e3)) (.fork (leaf 0x19226444809) (leaf 0x12de54278))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xc3d802fe)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(bitC h 48 1 2 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ae15c23817) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da394718a5)) (.fork (leaf 0x19626c45883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e234467851)) (.fork (leaf 0xe21a433829) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ca354648c5)) (.fork (leaf 0xbe16c2b81f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b23544c859)) (.fork (leaf 0xea1cc32855) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ba3544e895)) (leaf 0x1622bc56891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1b61742d81b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1131ed)) (.fork (leaf 0x1a224447889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xda1ac2682d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x720dc1a833)) (.fork (leaf 0x17a2c4568a5) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a23346284d)) (.fork (leaf 0x1ca1a432845) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023e478881)) (.fork (leaf 0x10f19b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb6565234)) (leaf 0x1ea2f45c8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b21842c857) (leaf 0xce595242))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23a472869)) (.fork (leaf 0x10e18d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61b43582b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb212423809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1722a453889) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x19231c62889)) (.fork (leaf 0xce19431823) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023e47b8d9)) (.fork (leaf 0x13e2744d88b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xee1cc33837) (leaf 0x13783e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1be35c678c7)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2023045e8b9)) (.fork (leaf 0x1ba1742d81d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1aa2744a893) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee35c4b857)) (.fork (leaf 0xde19c2782f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xbe16c2b853)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1be33c4784f)) (.fork (leaf 0xee1bc33863) (leaf 0x12d82a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7506a)) (.fork (leaf 0x14227c4e891) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1151df)) (.fork (leaf 0x12622c41803) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbf57723a)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea39452865)) (.fork (leaf 0x19a2344580d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21a432829) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2a4538a3) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ae324638c3)) (.fork (leaf 0x10aa13) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1b22644b889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba36c6989b)) (.fork (leaf 0xfa1d42a835) (leaf 0x13683c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x17e2ec578ab)) (leaf 0x1e22c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1a625c49883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xe21bc3382f) (leaf 0x133836))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xee19c2b847)) (.fork (leaf 0x17a2b44682d) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x87)) (.fork (leaf 0x1ba2744681d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021fc3d86f) (leaf 0x125643274))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xba56d236)) (leaf 0x1ee2e45b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xf21642a849) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19e27c4888f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba35469855)) (.fork (leaf 0xe21b43584d) (leaf 0x105603262))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xde19c17827)) (.fork (leaf 0x1762b45588b) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19e3346588b)) (.fork (leaf 0x1ca19431825) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1b627c4d893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021e43b875) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb255d2b8)) (leaf 0x1762dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xc217c2d857) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23d4798b5)) (.fork (leaf 0x10f195) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61d439863) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2023c440871)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1c2344678cd)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xca15422843) (leaf 0x11620c05803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x19224444809) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xc357f23c)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1171b9)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ca38c52865)) (.fork (leaf 0x19a2444688b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1e234466851)) (.fork (leaf 0x1d21e434867) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xae12423843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ca35462845)) (.fork (leaf 0xbe15c2781f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1141d9)) (.fork (leaf 0x1ea1d439835) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1da394568a5)) (leaf 0x1e22c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1171bd)) (.fork (leaf 0x1b617c2d81b) (leaf 0x124898))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3dc3f8780ef1d43986706e)) (.fork (leaf 0x1a22c448889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1da1b42682d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xda19426845)) (.fork (leaf 0x17a2c45682d) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ca1b432825) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x20238460881)) (.fork (leaf 0x1ba2744d81d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xb8569236)) (leaf 0x1ea2d452835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(bitC h 27 1 5 (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(bitC h 29 1 5 (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1b21e42c857) (leaf 0x122894))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x11518d) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e635c69893)) (.fork (leaf 0xf61ac3182b) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd212422809) (leaf 0xda19416825)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b234464889)) (.fork (leaf 0xe61ac33863) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x110a1f)) (.fork (leaf 0x1762744d88b) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xee19c2b837) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1ea3cc728e3)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c631461883)) (.fork (leaf 0x1ba1742a84d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021c436851) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x20238440861)) (.fork (leaf 0x1de2bc558a7) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2402803004003004)) (.fork (leaf 0x1822844f891) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x2023846c8a1)) (.fork (leaf 0x18624c41803) (leaf 0x13c848))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xb215c2a819) (leaf 0x121812))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19a2b44e88d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1b635469893)) (.fork (leaf 0x1d21e434865) (leaf 0x1308b0))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x13e25c0f817)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1722844c889) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf21dc33857) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1ee3cc5b8b3)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x17e2ec5783f)) (.fork (leaf 0xba16c2a81d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x13a2644a893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1de1bc35867) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xba14426845) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1be3446784f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x6604c)) (.fork (leaf 0x1be27c4d81f) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be35c6789f)) (.fork (leaf 0x2022043e841) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xbd5732e4)) (leaf 0x1ee2fc5b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1b617c2e85b) (leaf 0x123896))) (.fork (.fork (leaf 0x10b133) (leaf 0x1da3945686d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235462895)) (.fork (leaf 0xda1ac3282d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762bc5582b) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ca1b434865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x2023fc78881)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1021e43a859) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb4561234)) (leaf 0x1e62dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ca334628c3)) (.fork (leaf 0xc217c2b81f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16e2644b893) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1e61dc39833) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ba3344e88d)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c2344678c9)) (.fork (leaf 0xd219c32849) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x12222408809)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d2394718c5)) (.fork (leaf 0x11e23445883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xc4d82302)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(bitC h 24 0 5 (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f22e45b899)) (.fork (leaf 0xbe15c23817) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da394718c5)) (.fork (leaf 0x15626c45883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c234467851)) (.fork (leaf 0xe21a433849) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x19222424809)) (.fork (leaf 0x16a2b4548a5) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ca334648c5)) (.fork (leaf 0xfe17c2d857) (leaf 0x12789e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23646a859)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1de33c5788f)) (leaf 0x1822c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x14224447889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ea35462855)) (.fork (leaf 0xfa1b43582d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1da2b45582d) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba3346584d)) (.fork (leaf 0xd219422825) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023f470881)) (.fork (leaf 0x10d19b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1ba3546685d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb5d64234)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xc21642b819) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e635469893)) (.fork (leaf 0xf61bc3686b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xa212423809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622a453889) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1151c7)) (.fork (leaf 0xce19431843) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x13e2744d893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b632c4d85b)) (.fork (leaf 0xee1cc33857) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ea3946a8c5)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x118a2f)) (.fork (leaf 0xfa1742d81d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16a2744a893) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee35c63857)) (.fork (leaf 0xfe1bc3382f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xb215c2a853)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1de37c6784f)) (.fork (leaf 0xde1a433847) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x72064)) (.fork (leaf 0x14227c4e899) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1121df)) (.fork (leaf 0x20220430841) (leaf 0x128649276))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11d88a)) (leaf 0x1ee2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1da39452865)) (.fork (leaf 0x19a2b44688b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21a432849) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xba1540e815)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x19e324638c3)) (.fork (leaf 0xfe17c2781f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1722644b889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be3746d85b)) (.fork (leaf 0xfa1d432835) (leaf 0x115623444))) (.fork (.fork (leaf 0xe214427849) (leaf 0x17a2ec568ab)) (leaf 0x1822c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x2023c4778b1)) (.fork (leaf 0x13625449883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1be3646b857)) (.fork (leaf 0xe21bc3384f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xde19c27847)) (.fork (leaf 0x17a2b45282d) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7)) (.fork (leaf 0x17a2744681d) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021fc3d877) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xb9d6c236)) (leaf 0x1ee2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xc21642a819) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15e27c4888f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b2354698c5)) (.fork (leaf 0xe21b435865) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762b4558a3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b633c668cb)) (.fork (leaf 0x1c61ac33863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17627c4d893) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x138840))) (.fork (.fork (leaf 0xae15429843) (leaf 0xb1d5c2b6)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c632c61883)) (.fork (leaf 0xfa1742681d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61dc3a873) (leaf 0x110619430))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf61cc35863)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1a233c668c9)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12e82c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c62cc51883) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1e6394718a3)) (.fork (leaf 0x15224444809) (leaf 0x12c651278))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xc2d7e23c)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ca38c62865)) (.fork (leaf 0x15a2444688b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c234466851)) (.fork (leaf 0xf21a433829) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ca2b452825) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ca33462845)) (.fork (leaf 0xfe17c2d81f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1111d9)) (.fork (leaf 0xea1cc2a835) (leaf 0x114621440))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x17e2ec4f89b)) (leaf 0x1822c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1161bd)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x124818))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1de33c5786f)) (.fork (leaf 0x16228448889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xda1942682d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xba15426845)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1da3746684d)) (.fork (leaf 0x1ca1b432845) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023c460881)) (.fork (leaf 0x17a2744d81d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf61cc3585b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb7d68236)) (leaf 0x1ea2f45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(bitC h 29 1 4 (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1822f45d8b5)) (.fork (leaf 0xf21642b819) (leaf 0x122814))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239454869)) (.fork (leaf 0x11318d) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e635c698c3)) (.fork (leaf 0xf61bc3582b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7a0d416825)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b232462889)) (.fork (leaf 0xd619431823) (leaf 0x129822))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x10ea1b)) (.fork (leaf 0x1762744d893) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1dc33837) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x18e31461883)) (.fork (leaf 0xba1542681d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1aa2744c895) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021c436869) (leaf 0x134838))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1b235c2c857)) (.fork (leaf 0x17e2c45782f) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x610a212422843084)) (.fork (leaf 0x1c22844f899) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x2023846c8d1)) (.fork (leaf 0x14624c41803) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1762ac4d83b)) (.fork (leaf 0xf21642b855) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19a2b44888d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21a432829) (leaf 0x130830))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xbe15c0f817)) (.fork (leaf 0x16e2bc53827) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ae31c61847)) (.fork (leaf 0x10218428821) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b22644a889) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be36c6985b)) (.fork (leaf 0x1ea1d432835) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x17e2ec5b8b3)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xba16c2a84d) (leaf 0x12589a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee3646b857)) (.fork (leaf 0xde1ac3382f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1be3446788f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x5b036)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x2022043f841) (leaf 0x126645274))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xbcd722e2)) (leaf 0x17e2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xf617c2e85b) (leaf 0x123816))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1da3946686d)) (.fork (leaf 0x19e27c4788b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xda1ac3284d) (leaf 0x106605262))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xda1ac1682b)) (.fork (leaf 0x1762bc5588b) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b63346588b)) (.fork (leaf 0xda1a432825) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023fc7c881)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021e43a869) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb615429843) (leaf 0x11a804)) (leaf 0x1762dc59833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1aa334628c3)) (.fork (leaf 0xc217c2b84f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13e2644b893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23646a859)) (.fork (leaf 0x1e61dc39853) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x2023fc4087f)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a233c66851)) (.fork (leaf 0xf21a433865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xca13424845) (leaf 0x18620c21803)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1922a444809) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xc4581300)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f22e45b839)) (.fork (leaf 0x1ae1dc2b817) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da39471865)) (.fork (leaf 0x1962ac45883) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a233c48851)) (.fork (leaf 0x1d21c434867) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ca354668c5)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e27c4b893) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xea1cc32835) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ea3545a895)) (leaf 0x1e22c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x1b617c2d853) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1e23bc678af)) (.fork (leaf 0x16224446889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1da1b43584d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622b45282d) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ca1a432825) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023e470881)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1fa3746689d)) (.fork (leaf 0xfa1ec3583b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xb6d66234)) (leaf 0x17a2e45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xf21642b849) (leaf 0xced96242))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23a472869)) (.fork (leaf 0x10f18d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf61bc35863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1422741081d)) (.fork (leaf 0x1d22a452889) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b232463889)) (.fork (leaf 0xe61ac32863) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x17627c4e89b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23746d8d5)) (.fork (leaf 0xee1cc2b837) (leaf 0x1378be))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1a233c668cb)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2023045e8b1)) (.fork (leaf 0xc21742a81d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1aa2d44a893) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xf61cc2d853)) (.fork (leaf 0x17e2c45788f) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xee19c31827) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xc611421803) (leaf 0x79072)) (.fork (leaf 0x14227c4e821) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x116a2b)) (.fork (leaf 0x14622c41803) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1762cc5589b)) (.fork (leaf 0xc21642b855) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15a2744888d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ae35469893)) (.fork (leaf 0x1d21c434865) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xea1541a815)) (.fork (leaf 0x16e2bc548a7) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1021842c851) (leaf 0x128820))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1422644a889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba36c6985b)) (.fork (leaf 0xea1942a835) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc214427811) (leaf 0x17a2ec5a8b3)) (leaf 0x1622bc48831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x16626c49883) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b235c63857)) (.fork (leaf 0xfe1bc35867) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xa213c2684b)) (.fork (leaf 0x1da2f45682d) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12c828))) (.fork (.fork (leaf 0x10ca17) (leaf 0x5602c)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021fc3d83f) (leaf 0x125643484))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xbbd702de)) (leaf 0x17e2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b21642a849) (leaf 0xd259d338))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xe21b43582d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xee19c1b827)) (.fork (leaf 0x1762b45582b) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x19e3346584b)) (.fork (leaf 0xea1b434865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x17627c4d88b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021e43b869) (leaf 0x11de34270))) (.fork (.fork (leaf 0xae15429813) (leaf 0xb2d5e2ba)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1aa324628c3)) (.fork (leaf 0xc217c2d84f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x114195) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e61ec3b873) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023e440879)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x12620c09803)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x10d1e3)) (.fork (leaf 0x15226444809) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xc357f2fc)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2f45d89b)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x120810))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1da3a4728a5)) (.fork (leaf 0x15a2744688b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a233448851)) (.fork (leaf 0x1d21a433849) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xce12423843) (leaf 0xde13c1780f)) (.fork (leaf 0x1111a5) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xfe17c2b81f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23dc798d7)) (.fork (leaf 0x110197) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1181d9)) (.fork (leaf 0xf21d432835) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17e2dc578a7)) (leaf 0x1622bc54831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf616c2981b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1121ef)) (.fork (leaf 0x340580a012223846010) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21bc35867) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xea1942a845)) (.fork (leaf 0x1da2c45682d) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ca1d432845) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x5)) (.fork (leaf 0x17a2744a81d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1c237c6789f)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb8d6a236)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 2 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1822f45d89d)) (.fork (leaf 0x1b21642b819) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1131e9)) (.fork (leaf 0x15e2444788b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61ac2582b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb214424809) (leaf 0x15a29416825)) (.fork (leaf 0x1762bc568ab) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d236464889)) (.fork (leaf 0xd619c31843) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1b62744d88b) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb0d5a2b2)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c631c61883)) (.fork (leaf 0xfa1742a81d) (leaf 0x12689c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2d44e895) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021c434851) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd219c32863)) (.fork (leaf 0x15e2ac5382f) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x640a813024043084)) (.fork (leaf 0x1c22844f891) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x18628c41803) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x11e80c)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b21642b855) (leaf 0x121892))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19a2744680d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1b635469853)) (.fork (leaf 0x1d21a432849) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xee15c1b817)) (.fork (leaf 0x1161a7) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1101c7)) (.fork (leaf 0xd619c32863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x112a23)) (.fork (leaf 0x1b22844c889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b634c6585b)) (.fork (leaf 0xf21dc33837) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ba354668c5)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x17e2dc5789f)) (.fork (leaf 0xba16c2681d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e638c698b3)) (.fork (leaf 0x16a2644a893) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xda14426845) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1de3446784f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x6704e)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe37c6789f)) (.fork (leaf 0x2022043c841) (leaf 0x13b846))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xbdd742e6)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xf61742d853) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea3646a895)) (.fork (leaf 0x1da1b435865) (leaf 0x107607262))) (.fork (.fork (leaf 0xb613425843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1622b45588d) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b633c6588b)) (.fork (leaf 0xea1a432845) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x2023fc60881)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021e434859) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb4d62234)) (leaf 0x1e62dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ca354628c3)) (.fork (leaf 0xc217c2781f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae2644b893) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235464859)) (.fork (leaf 0x1e61ec39853) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1da3345688d)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a233c64851)) (.fork (leaf 0xd219c32829) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d2394718a5)) (.fork (leaf 0x13623445883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x11f80e)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11de57387b108ab2a0c5324445883a1064115443183f62b62203ca7b147e2aca200c089055e03fa1ffc8f911e608da1fcc9cb13a62bca1eec96b07b90fbe1e6894b07bb25bc11b43db8682089a1ecc139027608aa1ebc279166e09d21e8c8ed15bd0f36570894703c2252a1e5c3bf0776089a1e4c387071a08aa1decf5f1edd0afe15f8dcc87730afc6e54377857e37221bac2bf1b8d0da615f8dc484d309a4671436784d233821b1c26919bd0d861348cdc86bf09a466d426d84da33521adc26d19a50d461368cd0866709b4667433184da3332143c287196d0cbe1438cb4865b0a1c659432b850e32c2194c287195d0c9e0058ca6864b0b4c62a432385a6314a190c2d318a10c3e1698c4e8613067c61942b7856e308a183c2b718410ae615c8c1485af0ae4609428d980a0b5c1468bf686070b5c5f942f795aa2272177cad1111d0b9e181888d15c50b9604f848d02550b8e56c877d17061dea16fc3c5044d0b7656f8559063a0de216dc6ed0dde2bca15fcdc10002370a15ac1f715b10ac656f804d0702017c0974295825600cc098428b95ba0dac0208372850f32ac1218cac84db3324665818a84d3335c1268cd88233326464b8b2718dd04260848c828017002c6498c8304d2002c14f82d3192604646228c5518ce002c169819f1926046464a8c7b18fa31bc6318c5305b6310a134cc59164a316a08ccc8318762c7461e400b85ba04641698c57053e312415f8c39056e30a4143826d05160a54158826900163db47b58bb88017002c5e3426984d22f52158c2b117bd0a5614a8bec85170a2c5fe426d84da3032143c2b518350466169829f033e0adc15c8c6b18da316462d8c55188a311c61d8c351846305408c828d050e2fd45fb8bf117ca068c5f14119980a04645ff42dd85a60a7c0cf8c7f190231bc16c8c6718aa311c16dcc3318562c5461642d998de31645918c5a85af0b5c5f0823b17c50b5e1438be485a7312c1228c4c853f067c15f8c36833f0b4c16b829f051a0a1c6038c0918022fd45fb8bf117ca067c5f142d78572305a169c2b718490afe15f82b9056a306215fc2b7184d0ae6607800318210ade60e823d183d0ad6136829f181509b6145826d17f50a2e14a828b17d50a56158829517b90ac615882b51ed63da45db42b580162f12158c26917a50a7e136828d17f109b6145826d17d10a2e14a828b17b50a5614a829f1ed23d9c5da429f80162f0a14ac26917a10a36136828717cd09b6145826d17b10a2e145828d1ece3d945d9428d80162f02145c269179d0a1e1368bd7050e0a2c7b18f61175d0a2e0058bbc850f09a45e5426d84da0a1c7b28f6317610a1e0058bbe84db2f34134cad31791002e5678bba801300245bd800a84cf00245bc800a84cb00245bb800a84a700245ba800a84a300245b6800a800f00245a4800a800b00145818006849b00145808006848b001457f80068007001457e80068003000457d80028487000457c8002847b000457b80028477000457a8002846f2b545688aee84572b4c5678aec84532b4456a8aea844f2b3c5698ae8844b002c56680088447002c56580088443002c5648008843f002c5638008843b002c5628008842f002c5618008841b002c56080088417002c55f80088413002c55e8008840f2adc0054205956a002a0f8caa5001507ae551800a83cf294c00541e5915e001a0f1c8ad000d0786455800683bf229400341dd90e2000a0edc86f00050766436800283af21ac00141d58e52001a0e9c727000d07463918006839f1c8400341cd8de2000a0e5c6a1000d072634f8006838f1a6c00341c58d32001a0e1c697000d070634a800683631a4400341af8cb2000a0d6c657000506ae32980028353192400341a78c8e001a0d2c6050005068e2ff8002833f17f4001419d800e17ec002419b800e17e40024199800e17dc0024197800e17d40024195800e17cc0024193800e17c40024191800617bc000418f800617b4000418d800617ac0004189800617a400041758006179c000417380061794000416f80121784005416d8012177c00541698012177400541678012176c00541638bb200220afc5d3001105762de800882b716ec00441598ade00220abc56b0011055624c8008828f125c00441258666001208ec3310009045e197800481ef0cb400240f586560012078c329000903b6193800481d30c9400240e586460012071c32100090376173800081b30b9400040d785c60002067c2dd0011032e0cf8004816b067400240b383360012058c199000902be0cb8004815b065400240ab83260012054c1910009029e0c78004814b063400240a382be0002048c15d000102360ad800080ff0564000407982ae000203ac155000101ce05a800480e302cc002406f81620012036c0af000901ae055800480d302a40024067814e0012032c0a50009018e051800480c301cc002405f80e2001202ec06f000901060368004807f01ac002403d80d2001201cc067000900de03280048067018c002402d80c20012015c02d000100a60158000804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x30662c80c118b5174674285d11d0d1bfe40f8b9510451be641c85d68def0d341aa82268de716b40c3826c8de3034406682268ddf1e7c1ee46ed859a014409546e59a361e2468e46db876211141f544d389a62b8a36bc4ab044d182611d88b50c7a1822368c0bf027e03f2367c05f04551b2e5728b5f0a6119f633e8c028a8b151479a46c98a8a3cca190c321191919ce3398c2e83ef07dc61f4625850209fc56e822b05f618941b946c5813e0b3413746c391a22b72360c25d16620982352cae108be119456e838f910e253a182ce35071e38da177cd6b0fee35b20ebcae115c60c140eb81df05dd1a8e74289711d0d1a8646b8a3915ad1a7e56e836b01e20db234ec3cb08ba115a34dcad910b218cc3be46999b4e0b546d246979af235ec6b58d6d1abe2d1c6ab46959c6a23ec71b469392f62bca348c0fb164203e2347c85910391a3635d881c8d0b20c440f4681863a13d2317cadd06df0dcc583836e83ff07fc56c443795c60bfc2cb84d4873f25b44b48af286ff2b8c17d84fd09b10c9e0818b0701fd0c8e04f85ad04dd0c26534891515c10b6630988ce85ab0b5442e8ad885a705dc2f2429f886e25c4570428786fe2b7a136c5650c5d09a611d860882ef05dc56b419f923a24641144109825e2c6c09a41078836105c57840d59c6a0e7c71b400b8d021a14134826d056e331c14383230612002c0cf829f05a6329c64b8ca918b20b640838c59192e035461541079866311c0848c59192e041c61d410998aa310c6298c6918f6042464743098612318c193811918ed0c8e1938119064631ec648800b19511a163388cf08d03340c679432f8ce233ba15bc32f0d020c8464882b7064631f2340cca50642322c6418ca319322ca464b4321856e31e463b82d905730a3462f42b7851a0c24632428d86421a0434282b7057219f414646858ce630c2340c1f7188119f65ff8059180119e66d980071b690d4e6f680051bdd0d1e6fd83531bf60d1c6fe435395ba19e46fd83531bf919e656f88b71bf919de75c84911d6d162656b858915c63c4451e8f128b133c4429f8f128a8b1514798858d1e5d151657185451e62162479745458a8a2b9a33acf4f04ce3d42192cf5700123d62191c30918d20c940fb829f18890c2619186750ce60c2233ac1f7188519ce615808b185919c656b8ce50e6e339a0fdcde1063e377a0fbcc3b014230f2053cad903ee029c0fd4669846e091411546598c2e1d8a32bc9bf137a2bca32ac001067e0bcc17445179df2145c77d4653831602843ef826e875b0eb447d8adc8a0f3be42838efa8ca32b843288ba9129919464a28ae083a32b642f181d10eed193e1d783a50455193656c885f0e32178a2f7c5ad0bde192e2f68097045517be0bf85ee8c933a14743841f13062b82323cae714c62ea453542df87820b7a322c07300da096a2c4c5890c871634571464195be0f24115804d092918d620480e9081d18be18e84ea8c5b1d7456b462b88be2b72314cadf091a189e02983788b1b2a042c68ae68c4b2b7413e827f050608ac1d0860315e1188e1178231044d187e1ec803b01f9186641e8ad68a8314d42a08af08c2b03fc41c8ad68c1b0f64115803b0209181e2c8828304b918160c2826e8c072b7429a83a306e50596118807680b709fc117816504c1016602d805915b1180627e84ff045517fe56f837f161a0e0a2fec909121e08da2fdcae1110e26b448d8a7d0be517e6570894b174625322fbc0a9019613c22fac3c906d917ce4a38ae08be3286457145ef84fe09da2f6c26f04ea02a42f5c281045517a641c883d08d6022407d45e792fe261411b45e584b62c4412f453f8a7e2b922f1c77315b1178618a84fd0bbf13d459a84ee8bbb27344eb8af280b7016c3208ade8bb70c54214840a851f35ac1478d6c8bb3029c1154499926212622ebc7330f82207a2eac8b90451170e41c85c28a8b3cbc7988545150a2b822dcc5590b71129e41c84a68ba721543dc88228ba325d44b982368b871cbc3538859104117064018af286fb0df456f45bf9a4234da2decd6b050a35b22ddc9d9134916e618e83848b6f0b3409b45b58e5e209a2c2c94f15c1145654885148b07163c12f451d8a3a2bc2218cad904022cd4218457f8e6615ee37e86f48af33c841298f22883f3a1420f8e868aef08dc440894e8aeb2a4454a84e88ae32c64097456f9cb239b22b6cec304a23b122b4cf3b0ad115ae35888228a6f14dc7a245698a6e3d0a2a8c55115c1159e182888b15c5157e351865a8aa30f945a783e68a9b1e0c3c38af28a93094c2a4454b9df2140477d45498a6613e42a785708a8b3cbc2cc8f308a8723c45c188ee8a7b2b744678ba7119914de79f82651e8114be3e187c10451149e56e88f71466234228aca9515e506be0d78228894f1cbc253420184022b62289c77317221dd2274c8f511ee2bca273cad70eb62e443ac44e589b22d3c26d42899ad60a246b644e395be23a45d388e689c30ec422b44d3910e29f450c43ef87de2b82262c4f116aa13ca25dc7410e960b8a253c7b91049126e42c8820893324bc11444978b9e2b9224acadf07022d4c1be438187022b7a247c7b915cd122e13285c282ef05dc3858ae28907160c573433d893e14c219bc33d066e089a23ecae309aa137405884fd045511ee56c81870ab60ad21edc34907b5) (ReplayFast.packedGroup 6 0x2bc2432c2f105d1218e18d82e890c30bd4174477381120f822ccc09d00fa1dca2c6c58d0b322b8a42fc53b15c5217601a81bb0e412136359832c88e311c44e18ae090970d5c1ac822690932df4021846d135a03ec423c08915c1210e4f889f304511fe627487f907fd21064f8883f91321d52236c83f136611b4570483f93722b72173c2e711122b7241bcae1135a17ca41ac72f106220922cec73b0d7e2072203c4fb0b3a13d2133c9b504ce210c203481b82062c4c07e480d8a760cec298480b8b5a06142754809810a03fa403c3631cf520167308e7a9007398473a48019c7639423fec1fb1c491ea67078e248cf3383c71543478cf20d1a3d3cd711b091e866b88d8a8f3b19c46ad47839a8a356a3becd451ac119a63348d368ef733e46894329865234323bcccf91a191a661b487a91d190da61b187a71ced0d8e1b187a11cc50d8e199879d1ca50cce18386991c790c1e0fd83631c4d07ee0fd830706660da46eb41fb83f63842183c685060e1e0c6ce46858cfa1df46c3467d8cea1dec6b946758ce21de46ae46718ce219f46a346718cd219d469c466986be19c4691435f86520d7c687432986620ca467d461f837206f43428ad6866f006c00c80bf0c3d00be007800d0476014c19b802e875f12444f043a5875e23fc48383a50cd11fde39d88590d6e20722bfc24313e61f042bf46739086099c4df8a3f15162aca2c4c9e713c915e654f89f8865f2ab444f428d851a0cba16bc28d190e0b5c3398c9e86630a341988589191115162bc85448f631ec42a247f59dee3c123f9cef51e091fc677b8f028fdf3bd478147ed9db23ba23f5ced91dcd1fa675383768fcf3a0c74c47e59d023a623f1ce831d2d1f7e7408e968fb3396473747d39c62391a3e8ce331c8d1f2e7198e488f930d8470d42bf9b220afa3e3cd93057d1f166b48d7c8f77359c6be43679ad235fa1adcd3f1aa1002e0058d2e865f321c198428d865e0a34630432f98ba31d2192cf4706490c0e7a38f4a8183030468b400b8182002c68c42b7860633f2060c7bb065e0d9c1ad80c1056e33123ddc3031a011ece1818cfe864b3d2419245379e7a14da2a2cf2d0a891b2679586c88af33c3c2bc47b19e1a15e21dccf0b077119de78483b886ef3ad41bb43759d660dd22b6ceb10ada19dc75e456d8ada3b223d4ce730f4f397c3d0ce4f0f3b38e434cce2306c707ec70643619bba0d8a1a9cddb06c10d466ec8350868f375419941fb86d20d1c1a98dd303f6378a1a9c3531be10d1e1a38dfe857f368c15f432b9b420caa187cd9f061d19e66cd830686d31e0c1b486791b321a646d446798cf236da3c1cd830efb35bc3bdcd590ef3350c33ecd350ceb347c338cd0b06bf0ca467b4331993a0b5a194c6730ce20d7c1988cbd19360ca2338c67119d119ce642858998ba31c20fbcbf103ed0ef65f781f6864b0ef419286751ea90c961928f5c877b0ef42c486751ea516261928f5a8af315e478f85891e2d15e62bc8f2687730ee478e85891e290ee62bc8f2486ef0ddc33b8ec086ef15b4766437586ea19dc75f43758ada3b2a1b1c36306ea07ec6f5437586a637e21b1c3471c0d0d861b0836303f637a21b1c3531bed0d861a38e0486a30d441b081fb1bcd0d861a98df486a30d1c701433386660d440fd8de486a30d4c6f94333868e380215fc2bf06661a646d843338cf236fa195c3b906561a646d7432b8cf236f2187c377061e1a646d6430f8cf236ea183c375060e1a646d543078cf236e2181c30306c603046608350860719c467642d785ae0d84199832b197d0b5e3388cea83ef0c3c0fb8673060e0b5c181867c8eef3c642ae8f1a8d4b3ab42308eaa8613161c2cd85970611059611e809902c9058612181b503020582349ce851d0e1924349466188ba2b8453e86a48cb708f4330865a8eeb2164346465995ae1e1432c4077847a02e404c80768af7090c2bd4773847a0592128c25112f227ba2afc23d0abd1dc65738a7f13e229923b7c40f16aa10423b6c06500e210323b0c413163610322b8c571026513962728ae28a87150c56f40b7848a02da3afc77715b11d763be8ad8800f001c434475b8ef22b623acc77b15b11d5e3b18ad687c30f845704755800221d23a9c25314a91d4650d8ae28e9f239c56f474d929a2b823a3c94915c10ba600082e88e87252c570474184a227ba395c8d715b91ca646a8adc8e4f23ac56f44d589aa2b8a392c24302c10f7e1ef8ae087c70f8c57043e587ca2b821f4c3e915c11276128849c87cf0f9c5704723847a01da1b5c36b15b91c8611d802e83fb07f456c4335800a0cd226ec4dd15c5136626c8ae289af135c57144db89b62b8a0d0c24d034107e60fc8ad88a6314c457246f584861bd2170c00705c10dee1bd8ade86e70dcc56e437186e22b721b6c36d15b91c7e50e8ae28e3b1d7c56b471b8eb22b5a38ac76115ad1c4e3ad8ad68e232884571470f919e2b72386c26715651c2e4698adc87070e0c56f437986f22b7a383ca6b15cd00260048ab88e07298c5734701942e2b8a310ca6d15cd14265348ae68a072994573432d847a196a190c5030a122bc215ccae3147216342f8404380862b743108ad681830cb40608ca11932050464b40c18e020c8406082b918ea317418781f70ce60c1c16b867d06062fbc5848bf08e030c846378c730572))) (q (q (ReplayFast.packedGroup 6 0x21c2525c277163209ca0fecad903fa2c2c0ff4871917221c2522c03b08d6040244dc89b09d5290e56e803b148311ac5074a3b8e6e14c2517c7af10621bfa516c2bd04b1288616a8853144120f641e8839007603e2515c72f093528a601d822a927f2b8c1148843127d288604f826e943f04f41704a1d80960b3415a459d90a6167250dc8531069077650c82950c6a08aa0d7c1a503ba06ba0f1ce1f15be38fc72086951c161ea20d4c72b0352078c11b4a19827202540984a1781f601ac07e4a13891a284604f8408941f2b7417f853b06d5281612c80af04b927e60c584ee93ef04f409f8af090cb0ecc18d886493df049411549ed95ae14ec5718709147a1c4a44bc859112d27ae4a0833093d31adc39a863b1111279e571887d0571279657089e507bd26565708089132a165c4f2cb6307c1278e2b8843d12d1126e35d849a93c3093411b49df96be13824e9c84310e1232e56f8a4711ee0f42343cae10d0e1d1a413c6b10dfd1fa635388268d4b1a943f4456d8d4a15b23d9c8c90f650d1e45b834683f7232445b81f703f638aa1a8c8b706a119f646481f70cfa362a1a9c8b706a51f2645b87c8856f232415b40c1919203021b1c1f7116e23241b18e74860f232445b81f7060d1ff60fb88c9116e1ff23cec8c903ee1e7233ac8c903ee19d21b4c1f7116e23241b4433383ee232445b83331ca10ca60fb88c906511a1646481f70d09201e0fb88c90cfa3612334c8c903ee19a21afc8c903ee0d7a198c8c903ee0cc208cc8c903ee0462338c8c903ee19c46b0435b80160d6a3d8c8c9116e07dc40347778eee1ec22a2c7770a890ee63bb83b88cef1ddc33b47ed91961fb23f5c8cb0fd50dd6352837486ef1a947548376939b232c76a49cb91963b5a2b3c6ab0d5a08a2173c2e70ace2b82392c1850e4906de11382df063610220d9c1b3036e089a4e4cae1045226d443d85f293372cfc29846598b7a35e230bcad70cb2185c3c2899a93731d1c5cf8742936b24844918228936702fc09849af868a26a607a822a934f2b5c3ab899b971a18b2100c1f9167a08021d2ce35074a38da4cbc45f006a03ea1a2c42308562bc219fc33f068a089a4cacae10112165c1ef499395ce1ee454b87028dcf32643738c96932316b40c38270931f05dc3848260931b1ee42e98855172620724c5cad910b21d724c4c843119a08a24c3cf011dd63bb24c1cef908de3bea4bac1f711920d7c2df86690dca34221b6c36d07130e241c58af092e727444d2496d8112022c2f9496981fa2c4408049619042209435b852e92bf0c144aece291c12384a270c45d09c1254e29b86c90ad225424a7c8b1116a08a2466cae314fa21fc2f8400b919233cc4a7800a91972b9476784b31da1232665c817719751dde3bb8ae4916f232457088b7119a2b72352c6a511962b724a8cf4d0649253e15b80c08e9b1d34570494d80ca018c07f46b98d7218e4444494b863a25262ac84ea928f0124018872088df28ac514823688cf119c2378af0928b15443ff822a8ec30c5420c8760928332640a08c96927f21f42f8493d8356068c11446b58d6a1ae41144687970a1612023c031008e1c822afc6870abd24e651d853e926f2b5c51c870909cd14fe29f8ae292670bd448fc31905d1144e2898ad88dd7180426246e98dd61ba4579491989d613cc18a80b50455243e56c87810e2e0b8a394c7290e551c9e2ae872692130e5411549018a662bc247ec781046d23ce43b87548437346c10d8d1c91e305f427f84c485af1b946848778851b39e47474119851a046416b44c7898e13ca1dec0430c3a03ea0fbc3bd008607da477ce131c511e6e68d879b1a391db607f80fb0eda00f411548ed9df228ac77d48eb81fe00f407d455195c2021420e855091d33a142178e8691cf16b418e840916d61052472c4ef16a613ca471cee11dd9237604f812a91b7020c14986c091af346c3cb8d1c8bcf35046a441c19d0a179c74341b1838206c43a141c78b0a071c2f948d5863613aa469c87b0ea9234604980b687a32b7c3938ba507a1233e68d878f1a3923366e785671ba1232e75584711d5923266e782e71ba122be27d88ae8e532dfc39448c78dea08a2462c31b0bbd230673e8e92916f373c1808dd0834f1c4c0d38714853f0a7c11548af89f22bc2456cd491abd22ae3cf871a91531b0c5cf870a914f184c114455589f2155427946638cc60cb20e9c5f103a61c420d4c70f03521caa2bbcae107de0f7433685768e9b0f7411b88810e9922965708887151a17ca449cadd0c3a28e438746439072224a2cdc59b0c85228e2d681870d892286482890315e516d641885b48187030c062822686030b9c1808ae0913f08a439c8268913b0c7c4b18408912f20c4449c72f10511ffe57082fd08320fa23a7c55d0ab21d3a3fcc3ff0ffe1fe2447c81d1726208a308c61104d1223613f817b10d11ce639d8739045121e643c88930ea91e1e56c8a470f0e1d7a445c7350e6608a20e4c1c90396001a444c61304d1220e25284a3044d16661e280c30b3121d61b68b4d06e121ce140809704e520de5708667151a2b84443883690e321f43aa403f807e0174080486f841e085422244ad8966127c2568ae310db29fc281486b95b2219c23d486984ee2c7c13c458d8b16163428146d78686031442e44a989521b5a433c2c1059e) (ReplayFast.packedGroup 6 0x7dc34c8ea0861f272c187434793960d1a195c9cb06551f1e4e587c6857f272c15f430793960c1a3fec9cb0ff90cce4e5833296e312141d8809f0ede0a542224b6d863a150a559cb990c411aa63548ab296d71aa44db89a493c3278411547278ab21c9a186c30d05d12da62358ae096cf0344028872082a7027c0a94b61830e13da5acc41300d210222d1c5a30b5e1c1a5abc94f0cf51156573891b08a9136e571817109fe136a5aac6a31ce1179e6bc869705de179a5a9c59704b1143e2878511045512ce2598ae48eb72b6431b875a8f3f346c3cf8d1c83a32b6431f885903a1241e71a89071c6d2d462de8d7494bf144452f45478a8e24e456e49098f46286a06ace351c6e03544844b4f8eba1d6402c855d06f12d2e3ab8b4996fe1c523a6c19703361d325a3c82d10762bca5a1c6370f0a1d7a1f7c3ef15c12d060028236967f1ebc44b4a5f8a1e297a13ac2c904ea02a4137496b92921564335c0ab09e90fbe33583ee91a3020c468488595c225ac44248c7859209ba396c175031a1cb437e8719118d23f604988fc967b061c5454b3b850609f45784b39812604d259ac2bd10492cce13f817f14952c3656f8383161a0a1a415c82b165f21444124b2d9c6a17f471b4b2b95be159402b837888e704e4562446988e611a2594c3c70e052c9e04f84850811272e6cb82bd1b2903064e580c1164a3442060c0c11a512c9668d8d1d1a122d0c6834b239c9a0f1c72546118d5a1842463c843118d2c862cd8a7d07c90e5647d839515bd2c762cd85730e0d21265a282568e172b7438588490e5503a607180e907cd2c6e09280f707cd29ae4d6846d14d603d41f04b198d661adc114406b95be015c244837880c701ac4c38063016d2c5e2428294962b09b42b2831d16de13b2589cadd08b60bfc14541f9806601740fc47438e86266c230c46115b92c3e353882896172b04584ce8f1d221a8c7388802960f2b5c3c087050e29221644286869603097c58b82608433246c5804211842208642224b0595c20f9c58b83e896072b8c580ca7d0fd91f1642a881c86cf1f141b38d6b1ada358c6ab8b46954b26b448d89a48fdb2b9c2818b9d0c411fae064881e86db2b742a0836c8d4b1a943f6437786ee1fb21a8c3770fd50c3e18783509397030469547ed93961fb24e9c9cb1dc90d862b68e8b1d410d4e1a988b706c238724e6c3531c311e561a98e168adb15b44e643759d4a0dd23b1c0430ec51e4620f8ae103821e543c886929313063c4e949338dee089c2548aa4923f262457147e986960eec499477395c2165c3b9473190b21fa235cc7310d712276240833908ad21962d7889c908324ac420484d8f5a199c426480d901a2b9242ec34910b92186251831b10c11a863508adc869b0d3448f436f86de2b721a0c341095e21924dcc8ff0c9e241c4f04871925e21c2304c6130c11143677c8efb0a0e14324cdc9b915c108061008ad89153266c572467b91522b7232ac4a307820c6c32a465f8f5a19ec32f884c90eb21d456e477b8f661dea57fc09302612bf6541850895f72a5c2844af9895e2bde258822695eb1ebc2814aef94fa2b9a576c6b110a61ee43214aeb910e2b7248fc4af123d2ba675183748b6316c43104adb8c7e178a56ac0350201183e021860f02012b4e48a8ae68eb71e143ad4ad185920f5a567c05302652b364438892959704c4585813295931a943f54ac787320ea4578413582622c3409a406380c6019c12e4ac581060c9a561ce8f1583273474f856c957f20e455d4abd944a3bea4c3c06d00e60972035c06b00de097247ec01f002e0b242f647b78f0a23f2377cd1b1a3a1e6c37747b58f6e1ed411448d1803e007400b85eb11a1254676d8ee11de61fd43bb853712a215a436489870ced2a1e543870c8c33186455dc8211736207a1d4ce35073a38da1ccce371c6a0e641d48ab995be1a5456e43ad9c6a2d8471b439d875a0e7456f4ab78e5e214c4124ab59042207c16a8b9b04e9175645d85d4822f045c322822a905f213c417882295672764558c9b113492abe40e8b891049054e1648130829f22bc0a781530c012ab608b822a93d7357c6ba49298ab613c45aa8a8884c7165c0448262851f31bc4f54289851e0a2457848d187b223422f5c27f0bd503b627580ed09e517c657187050be12496492892904512aae01a836a955308a429786bd10390c8609e813f06420f62480c53912012a9e56f833b05b90df656f828716a20df2552c31707662182551c63d153f1cc430782688a1b143457846098e621822302c5ad0c09147615e82af0935145e77c8efb0a2e1472423c9ad108d17d656e853b0be91896312853b15b902e605c80bb044d11a62348af09533272c77145fb811217ea335c66b046d2a2e2ad84ea9513156c2794a858d7e1af41144a8195c20bf41f14a7b82562c840964a6b88da26b41f24a698d7e2872533c1770e012996332887f04510c062078b5108190b9e18082e715b90f8e57083e916260f8a531c2fd045528760c4817314391c463888ae28c4b189456e4a61813e103a32dc04d0ae106c657081b10cb5297e23780030455189643a803b0c492876418888b103d1d4650e8ad88e231d445c6871094b3000c214822a8beb2b7419d85f494ab060c2754a53807625a2528cae110fe29f42c2436f81ea045c1b7487193e2)) (q (ReplayFast.packedGroup 6 0x20fe489883e95572aac56e49f596522b9a2d3c5a715cd27a635d8b3e931310742d683b10902025c18e84148433086457348a583122622430c4b313e900be05d802e8fd32294570429d81920a723b1c1770ec5128e25187e88f4f22d44f443b3876621821a3c7a7068d30f64d68972950f27dc4d9465b8276196a03bc07d00ed0c2e18582e882cb0264095408f8102059203dc08f00f527164e28a86900f201c1a34c37810e02da28fc51f1df1301e16a82c91039231e6ba87a08e9b30dc463467d980e17aa187c67d061d15de2bb874c987716fc3be47a78f3a16f43d3428d851a0dd2473c48111cd2f267208bc8982b1a9c42a8c1498730f645654c37985635d261ac15d15e10bde18f82f698670ec422d845698630c541154685863a1a12617c2a510391f1658c87c4985b2a0c5734c2b85de355a612cc25068d2e462428b9094c312145304289868e0a243d34c2990aa1a32613c9d31de1240e71a89031c6d30965ff87a6920f382c56e8adf1c420c145ee46c99c6a38dc48386c883c72f241d681e2984738a46054c218192031c40e4c1f8b7a35d260ec58f13ed306e06482ad1039300e2428c02885b3a147438425884a10b4578415182a2053a60ccd8d0655305e77c850f1df530563d18833104525fe217897e982734945e24c11867e218a607c8730a1d303604a842f0815302e71f8bc898130b341724c0787422cea602c0890db5300e04d84088d8b2d141384181845e0604362451f8a3e3bea600c5bf1a952b6e42c8ada97ff16fc3c14bfd9d0a3a1c474897e97f725ec3a04bf99c2a38a24bfc98512fd2fde5608e131d1e38a473c8bf59c7e2f24732479794fa1e5a5f9ceed1cca3b845f8ce7915852fbe6c4830e93df16fc6a58d5e80f701ec391441388262d644f74275813e09d25f6c6770a892fae2c98af0862f0c5c174468596b20f22290c685068d147e28f85210455243e56c8853121d2fa64438a7d038d2f9e77c8bc31df5288616a885314422d1404f827096872d0c56c4be5812a2b2a42ec0510176217253dcb19045218ee31d8268805f00d401741638ae2058c53d4be3813e29ea0b1c16313ed2f8601a872097bf2814306484d8b3625b2344c68910992e5e42c868f172e2082400c7fd060e20045c3c3051c1115de5c3857697bb1ea4400496f92de266a5edcadd08be0daa57acae715062bd25ecc3d90ae12f5e3dc8ab6911b22343254bd5812608aa5e9c095028a108c05b48a19c6a228471b4bd18f7a1bd638c86f489b313645714bcf93ee04225e6c5f310fe159a5e5c63d04d120fe43f883e87730ee42a248a58cde22925d7c8e9045610a674284291d0d2d462ee89a494b33a1474388e914b207022afc6650abd1e5e44385f28f1f1e3c3cb8236964721fc42049cb8b66169431042999ad60a646b64951848a08da0d0c17f03410cce018833291ff1ff440046c991fe08da2b4c6c90ad107de5918baf16a207da437c86f12a125d65d78b5112e92006591880083f72ebc5a889cb03f519f65a88baf0cf91f6659187d88adf2c8c2b7436396462d445d789cb06c51ff65a88baf0ff91e765a88baf0f3919d65a88baf0ce90da65918baf16a2272c1b4432996a20ca2342cb51175e1a12403cb51175e201a334cb51175e19a21afcb5106bd04665a881188b7f2ebc2df4671975e2d44338435b975e0d6a005cbaf001634fc6a947b196462ebc5a889cb0f6114de43785368ad321bc2b44bc9964639525e3cbaf1a792f165d78d3a92a72c8c72b48a593822292199c0450e41050e161814315fd0c1e5d78b2316a20c1c4008bb106651516437854512a52f0e287824508dd2f062cd8bbb13c92efe0c28a20977b00b41c24bbb94fa02245704bb98b5a2cf25dbcbaf16a233cc33447a18f420c3a5dacae714fe2bd25a9c16b16a52ca62848bad165110c6019805d08612ab6038805f1559132e26484cb07c12e164438b8497672b9c48d8afc9763387c1d68e2090df3cdc2d78f388bfb359434b42a787fe17f456f8559069e0c742408382853b0b541538822842321bc108810685330a7414c822a975f34c411a8d328cb3355c6b1865889bb172c57344d989ba2cc426c4ba78bd61b025d2c47115b923267768e8f11912e8e54c8ef0973f22f445f82288f5b28843d68820955711ac5554b1f8f4e0d1a2facadd045600ec2fa46af8d5e22fc551441188222c7c2094b9b96be115a5b1c46b16c52e662448b91817e115a5c6cb51190625041af4b898b962b925c1c6b11705249611489250ea905860b5816096e726d457043318bd609e2147cb5106620a3a5a8cc590192316a463cd4b1abe2d423d6c09f118d1eae3ca8e2c8b4f169c1da858b16e6120a373c7ab0f5a08a2149c3c905260e2212dc17104b50cc619881190dce320a5c2cae1135a16125c1c83910411ae645d86b894cb022c0448746893b2b843438a650bf1052e0a583a709392d8e57082ff13290dfe57182fb06fe2cc426e49e1812a2d8a4bfc42912fe27825c0c2c916e12dfe571822b05fa11f2508c5ad1421284e18e85ad14252df641986fe96f71ebc37f464f9c6a193c71b4b79813e22da5bbc30f1aea36225bace35137238da5b1c42f0edd2ace1d9822691932b0477048b788122d8c205469995661c0a2b6c4450ec2103c04a822a87d30f8403683e883ef272c2b688c9116e) (ReplayFast.packedGroup 6 0x1acc447491d895232523fdc7fb0ff120de7048c588cff19fc196438195be0dec5ae838086e72b5c2a6872f06e62d1c5a4437395ae1cbc2a683728e472b8448e883681030204391421b9a36347456b86e515b2086c6494277844e188c0c282768157032c055827088b72b7422d8a0e94831ee4381414994822b72097c601115e012c1628149025d301648d848517351ef645e8a848cfb31bc64189410cf9071677587bc8387070c0e280068b7f0a3c3d98d1118261de42df8c051a8219d42de87a09957186c4d3406b869e01aa654cadd14722baa241c5a5090501ae035849f0de5329e4458c66809f1204027805505be104a26bc17109fe135a652c48d05b932865738a7d194130f64598c3c921b1e9c114490b92162432321c8fb00c5038642c864281b7036c0708ca382e2095a650c8430a0532460b585e48a3705c426a84d70a362402631c83918c531de05d872082f705ec63b4c8190aa1ee410a4c6b90861b5e297850280d71bcc03584b1095e1b5a57ec94d158a01c4205431787820c5a566c38715992bde2b787de938b28dc4e249478a6a0e2c3174293870e0e3414945b386260e1c1c2406b8b962b9c0358ae314fa1bcc2598503046a2b7444387110c421fb42d9852d0b32158457e84b1095e089c061894680d72b742e58ae7193a01ac1e389b504761664379834d15ed303e2f58397167522ee41d88ba90cf219c13d429399020a4a566c31107052276443853c90e70adc16b8c13051e303c6884849857a21222f8c93d0e250e263c2871c83532b744438a7d15d606a430988430be10dce5a3875686bb2b744e08acd15b90866189822a82cb1a9c63740a3871215041b9406b869e01aa048cae314721c24269406b8ac221cc246805718d61bcc06e84b30b962b9c24f8ae314fa01ac04887ed078e086424680dd063a12c41c286f106ba2272035cae715c629f425980a315ce248c56e8ae3193a26d418e806a81471fb428182351145024624680570ac2027c1668c09025a05943788091014609e4101805d0bd5115657387af08a9303e68485c318dd2bf618e8187181e13b2439c873093e1bca439c6f30b96328406e859918d212cc1738ae715c629f438885610b5a0c74258818719221b5c06184ed15fa08ec4a38add0a2208ac64e8873136a08d42814ca1890221542e58ae70f721bcc259849f15c629f42818219124624841e3888b0b9e306c3e28457193a18aa031c5eb00c608aa2dbc09f0b6d05861178160993f020c05b4c95844e188c0b046d78b321b5c1134c459382187429e4b5795ce29f46224b0f9072325210ac839161d01ae0358add1472184c10a8b56993b2b8c51c86fd13e6134a57dcae70f722bea64dcb9f0d512a260c38a88992b159c40f4c93842608aa57ec0f715f9324606e8af6917726fc45d4afd81c613b2516cae70f5e2bf2424c8491459323e0618456917729e438642d995ba22ec16c4c8d95e22cec159825c991702c412b413585aa04d2073c0e71409322641c86a71041321e166847a897f12fc27a4c69837631a2642c0ab016a07f2394c72915b9320614d8297045531fe16b8cf298fb3c1c33b4c7b81061852486c90d15e531e60be8a8898ef084c1004c758b361c4255ecabd1df131ce041810280c7020c0314c71857a20e407d4c6d830e09ba373c8310dce207a4f5cd4913d62fba16bc77b18260b5c5a74c6b81c603c41c24b3982722ce247dc27f11f50df61c6837c82cb06ec0da82270de20592634c1b5044d23ee0b885e48daf015436b421580ae122403588fb0709083e10782150455319e3d7883117152bfe09c8afe98cb02fc166809f090a07725c5c81f171620923f5c2ad0fd5318e358881e865735d41954c119822089a60ac119051e320c60a8c6e987f1e5461f4c5b851e316a623ce791c2a311a23ac45908ea2e6a2aec55d15c92e366378b8c98c3390c3ec4c5f9cb6200a177cb1f05de19f262ec6951c15316e3bd8c1295d72bac387434b910e236218bc34b062d316656f8e1f0d2a2f72368c4590da1193656c863f0c9a1f1262bc459115d314622f889c87df31441f74c5595be38841828c2298a712144ef407b80f6089a628c8810d0d313e4fb80fe946b176c1154515946a1452626c3b108ba312e24280bf173531262b38b7c988f38a45fa4c4590861fb2192c09b0edd0c0e181832498570254099430f8f4230ac18746118c7a18424b7c66d12dd310e0e381a90b0916ee35d85ba986b3a3c1ba4a31939a38b2419ce9106e91456518851483ab075411b4147828e30d2413c0c908e51e363d78833104d17ce33285f28f171e2c3c68af28e6304641478c8318de20cc3984c4182321de261fce2d183f390c5e249539c12254a585c805161530166a08d490efa307a5f6ce7f1d252fa6025860094bf121404f8aca93a71bc437649538cf2302c5e486951c421ea233ecd410cea2c7c2de43a796760e9c33e486f830a292a149c29305220e223fac01f012617b23e3cef914be3bea3c7cd1b0f1e34723dec9d310de3bc42a58eff0fea2fb2319c6330ebd1cb60c887bd0e590d4e3e38352857f0afc1a947c98f8e1f2229bc2bf0f910c0e29b83028fb3254c3ec4bc792a639aa5e2c9531cd103060608bc68657363c1954b4f9a4e2f1259fc45d18092ca61718b4e8c2b0af430a47978f2e2b82489cbe915c1)))) (q (q (ReplayFast.packedGroup 6 0xcf629d833c97272aec63f8d4f0cb2263456b471b97261c6a23dcad9030e156c33b809718d211ea602c2350eea1cbc56b41b78b5a06da028cad9037601446024d1f8a9e13e466d4b6396c62b8268cc85905aa0b92622c01f00422b7c19d83c90626156458641dd83ba2b921dec45d07792dce0c184c48b47311456e41dd9242248c3848a7f0b9e1ebc418888b0fd6207c5d58465195a2b7451c81dd13e6210c0d7888883bb248c490888b171632b456e8915090a209416a8a19078e168c2698cff15b2027c0ee817f144122263098ca880df05cc2ea888880cb0194037827092a31e6c4a8821a8ac7022c0448b73065907e656c8563030e07e268bc23517151b3e50b86cf10e934561148899124930ce2428c32881b0c5420c840c9a2727644598b6a9a0334045734d0f90862ed2686c76107b1342e57389211941341657389151941340e1ac83329a03210c53f8a3e99ff127c2ad88f10bc231e41ec8cfd809604222ecc5d907c933ee04f833096db2b9c48d8ca096572b7c246831d16551bae56e89ad15d51a1e18f8b6c8c63127c375460b8e8e1a1c04580fa84d3182c318826891a7253c4694cf9817e25a2362cae107621fea137c6c504dd335620f8e8e91131cd44444c37812e30da652c31d091a1052643cad711161c4a151c2bd0546208261ec9d90f4930462e58ae696272b741a18b1289170a0c245451989322b9a245c51909152d36023822685bb0c74405414f829e0b724bac97515ad135e57184db169a135a15ac6ff103e208c56c82d500ae0ad439b8ad68e871d0c173836a83332b840c9819907ba24543a343098b0e0c245734639845218e444f4abb81820adc6794a9d8b5e2a72051c33b0145146e28d8ae28f5b2aec3d6430f861e16fa1f7cae113820fba37ec2df182119a633486fc96bb31a45ae4bef8cd22fba3fdccd515c1082e10587fa980b321c56c4bab878e301212cc83104b12b365668ade9753329456f44d789ae2b8a4a3c33b128d05ee0bd8ad881c31a9c0704b85922230f2308c73b0c21209e358882692df25bc5704a6d970a2b82526c55d149928fe57387071756140a4e2ca6d15cd22ee0428ba8895728fc45d416189560582422c845138901de11880768d13245c344429f853e3a1216bc2d715ad33de00d8017043533c6010801d043533be2d6840a99db2b8417c8419160933ae02180fa99d30b3433f47db8fb6223a673c5ad0bc11046222841099cb0c7c44c8a1099c70c540bf83d899c30e0c01c83788cff027c58b465d8cba19fa4a9c95315b928de29d88a88e1b28dc53b870c82a30544570496d85ce25b2520ca4115cd337e58483748ba309342e8468595be1a1418e838299bb1edc17146d78dae2b9a386c8450e190c36175830c8c8723ac32143b99dfa3ca41dc4cdb89ea2cdc2784cd9869e2e62034c07300d209c214fce8711d20a7a3b9cae105fe1dca58dc60109b1054617883e0829f0d3c56f414d829e05440a68600901304e440440e9963603a42784cd783fe00dc15a4cd5810e10741f24b9988ba2e624c9c99315cd334e0a086e099a3030c4cb822698ff31fc56b461795ae20e4397861699271ebc53486e6947b2b9c493899395f62eb44c9420390862b9a0d9ca7d1925015611381b300aa080a16ecadf09020b722c5c59b0b161c1a29fca3d0a7d2df63538b7c8cd719ac2754ccf8a9e155c4fb4cbb9976095c05980a9040133361f98e8488f711ec0ff80371231332e18e896a999317ac11585e5014a292a663c0f5082911f6571822b05f611f2662c4fd06fd20d63d78834998700ec09d80fc97df1bf45f741a995c22b744d68ae314fa28e45c28913035131e6115860118f133067488ac084b30af40448258997f010c0804cbd85e20be405c822b148b0f645224cbb814a02b41004cb9966619022ecc8eb08890eae23580350d210e9e1fa8aca80c301842ec43a384fe0a041d383a3075608aa1c8c391167532de0c382cd04f532d62a7850509e929be53f884314dd30ae09c8c2a99670c7c44c88b6927324e42984cb180861a423d2c8b31549120e2418ae68deb1e9437a45e79a9219646b285e6995f007400b8095088a103a109c78904262b62150c2bd046a0a8440f4ba9883a025409c80b69387016431f82dc88c3270c2304a238b5a10520d0c22b0bd606823a6c91903f916de57285b71c3e01ac56b46fd851e1ecc6888c131a9619c43a685be8b6f2b945af86fd0b6e2b5a37ecadf09020c745954697896212bc0614677863612bc5dc45b78b6e2b9405f8ae3078e32b46028add08ca221c51c8c9d0a7a184c4da45b795ca173c6c085cb1e5217242e28f071242248c3dc8ad719e6222c15b80c1001632bc42a87c518ce08546a08c6f1a9a0a3c1b382d71a92359434b8c1906a6246c05f855b122a127c478854b1dd63a6c7388ba9090a32b44ef8add1c12396c34a87950fa638b42b78e43178a39f43f38677090a10a45d783d9009616da33bce9315d20ddc3f78777060615a433b8eff1de22a6476e857f0dfa221c51c89f30316288c28084c4995f246c57283c7017e11d424f848516ce04bc4948186995b0f1c05f845f1809151677f86770a8932562e5864699272b9c48d85028ecb187451c876497cb166448e430f8cea0c3a5b3c13917c9201e6ab880696bb089c4258b668653320c4a083289693) (q (ReplayFast.packedGroup 6 0x2522681c55919b521ce08c887319052a365708a8d0e8d303e4478ad684232b6410881fc9113222456e4bc995ae28e45e447ad863a1234313439b830a1eb21c8c391073617aa1c8c391181d31fe3d086588c4f2b7c37b8627044d316e3708bfe9793184c5c94bc7910e26b439545d38d76174a2c1caf11676160a5e2cd570b7a357c1954bb78f5e172c68041198232304c5a78b2518812e266b88d11169e350c67a8c4095772b5c67986e518b529be1ad8d3e93db1e0c3d083670cb235d24e6ce45178925d67228bc68fb339143ec47fd8ffa2f223e5c9cd0f9525ce4e68e2e8f2b1e543e549478f2a38ba469cabb1a991ece55d8d4e80172aec00540c1818235323d0c0c11a9d1e0e060800a8efb25d43be477b92ea1e0a334c9751a950a3e147877a8ac70a3c3d9411982321dea051c0a315b901ee378807a88f719a43d0422382e6158a106c09d08f50826106820904462b7427488b30e5106460c888d28c732c6431c430f8cd20c3a49bc72f10a220b4414485f813e2b423adc75b15b112862508ae48d431a8456e41b383662b9a3eec2bd1a511f6e53e89368e4b08bc392448b8b1e122a066c18f1a1501be0ba806e811f033404746998d322b9a2afc9230abd1cc60688d028547032415145bb928e2b720cfc8b3135a067c2dd46df857e2b9c2e58ae48cc7320c4a0867085af22cc4b942bf85ae358c56b8d271b021ebc5728d0915762b6460a8e0b1282217415f82d71ac62b5c69387af15ca2b6463387370e661cc463387370f5e2b64353888f0dbe198c65385cb0ee22b8c29d84a08e6331bc14787311632172c3b88ae30a76128215fcc83023231fc6b082bf183235cc6b48bb718de18745c4885f0fba1aac3ed866290bf1ab450e47dd90621ebc1a1855b095a217c41289ed0fba14c45168a6f036a35ba42fc88b14761dc442f416582ca320a693cae508be358c69383c71895349e4d08d269ac7173c5724d2799262b5a5c9cad71062349a398cabb18fe35846c08b931ae90b5e6bb8ad70e5e1ebc39887b30182360450d8d63057e30646b982d719e535de2e78ae49a7f0d9c69f4d7598320afa69fcd3f057d35ce6a786589adf35bc5714c15982a2aea6b2cd570b7a1eea60ac00b1ae6359460a4d739a9a0d9c29b8d810b9e2b926b8c1190f6535be57083cb0ee535a66a78d4b0bf9038664180e118dd30566a08d810a6e35846b18c1518fd359e6ab85bd0f3135962e78ae4962b061c58a4d639aae002c2de87ba9ac3002c6a783668e371c6c56b47f9893e1fe26aec06b15ad20de2e58ae481cf19d407342cf906e2b720fcc14d15b20b3c0c381f900ca1802047c3bf011d2e962e78aae96972d2c56b4807864e2e9407f40e785de201a06fc3d901be039a540cae108322a02584c8051611302602b8c08808b08ac1ec80450ae10b1e16a82c7111d356e57083b119d92ce605e82c91671356635d8c3c9a4712044ef471380861c4a66ac0b907b2021456a426382e217ac1314c559cba2b844028cd4897f12fc1744c438d4e26320f1cc5503c6302a61bc281083a30da4c9c1d31885161e2e58ae68943156c691407b85be01ea01cc03900be15c2241cae70b0e128411984828f53302c5e48bb10f511dce570846b0ee51f5e01882268f7f2b9c49689928e3b08d416a87d70c95157e3df855e8e371c6c38e4abf863e2ee21d9c6b1157d0d5e1ab83b2971f05fc27f84ee96872be44a5475b96862e3c3ad4c9995ae06240b98a390c26321a64bcc990282325a6aac0c9055a20726a9c4850261354624280bf16cd25ee742897b1d0d351e5738915145935167108adf0f961f4c5c387948a8b2a642a2439387260e422e0c63f0b81350e56c8d070dca2ab269fc5e718312b6e56d8ad897d313f427f83d9090a042450c8be89a7b153c2ab8af09a7714bc0704d15935a244a5d0cce10455174620984f4853f174414f47f9862613f466d47d1924e0f1c50947cb8f961f445d88e2c8ef3178457146e1851e1de22e0c9dd0dc1082e47b88f5041617043fc46a197421a82558c91115612ab66888c1287c72b8408383e29557165c47d434995ba0d24555460b95c21614230860a87bf1af435f87bd1a2903c655683d901e20f7a48cccd7123207fa367c0fd0d3e1b3a69cc3211595334e66980fe8bf7022c2fd4d378aba156c56c872f0ebd27d623589f49a6b1cbc56b4c578b9e2072231c46318ad34ce45985ba9447109c511426784ce13a2698c48502a53476468822a9a370b0c5434c2385660d121bfc37f0bd52f0657089110b091e666b18d78881f3384209407395be387c34a8c2280cf019c039840e8f27346c68e87930f322bca38fc71f15c527d653e8bc0876b0f1c1da89f49a5f222c64049518f3e2542208c3b1082134b62408acc9a5735042de852094cf1ee438349378b362eec1f0488d99da223238fc17714ce2eb438f430d85be0c323b2c93715ad0c2e176830a8e0b1c143b24d21870e34823d0c79d0b7a1e8258ec5af163934a6418808916a5181630281b68fff2b841d887fe926f1874389472582d61c92285cad7106224da0e2c37703890c8619085050a1627da308c229129e18425d0cba10d85349e3848c86992724bc498888b192534960bf84f29a47127c3654c059a4608bc1188227180a19dc56c4d23980a01422a2cef10fe21512690c2f906e1) (ReplayFast.packedGroup 6 0x2b8c024437595c6116c5704101837e06ec56c82050c9e126c0148027004a040435889e306ea0124571437595c606fc57381bb15b2193c102849b02021ac409c813b0a3e3ca456b8adf1e0e31bc6418d8117ae1ebc2de8d411aae1b9470f8cf31282341c34a88ff18820adc6a18c010e562ffc58f8e1503f61ff473387a10cb230644b989751cfe27b43e582e50fce3b7411a8eeb04b6396c2cb8aab07b20bf459f425b900a21b474a837506a21512080c23b15ce06fc29788b915c624bc3d7823503762b64102864f093600a4013802510420b5408082050c9e06fc41081bb15b200a40138d1882032b7c2368491087a1e944d28ae1088e211c4db85970202096c53583d888db027c09543818ab21fe2102c1bf15ce33cc15b8ad70376350c3d08ad90dca36046838029004e00940158011001e08ec00682bd106220e46a08c6f1a92179c53786e118321cac3e58aa9046a14bc3e088110f72355c2de8bff163e38544b982e517122b8472d846d15ce14bc4978b8915c20af44f88a7d10fe2714305895b15ce14bc49789f117122b8453e89c5057a21fc30581f10f72204411a8839105a20ec39385fb147222e4552887118e23344385843d040a0c7c274890b07011c9e56e845f0b5e027c24285db12c111b65718b7915c62b8456c8ae70a5e24bc11a8bbd117a27445c289a515ba11b429d8cd112d2285c43a86cf06d6022c02f824d11f60b9c2cd860b03320f744dc817f0c6e1c9c3184bbd95c6012456f4b799ce22de445c8aa5092201242de8d571e521b9456f8e1f013e067c34a8e290266320c7838c0b183e250409d88ff0b5a2ccc7328e7d175e201440187e703892de65718839057a2b7429d809f08be1b3c13f817f17792aa60df8ad703762b640148027004a08ec3278b7917aa2b9c3ba81b3019a27cc55482d5090a2f8a5eacae1011211746384bbd8b5a09ca5c4c08908ba31c20e2ce951d1e0d841ba81c496f300a40df81bb0c9e14942958027090a2b8c56c8775093e2de25bfc13918e52de65718571027604e430084d919b6038c1ec817f0b5a13ca5b0c6a31ce239e25adc4db16fd2cb622283b1082902ee4188848808b02ec0224b2b8b2e0224555817104fe0512106c20d04dd2c566878ae69613156c3184aeb8922274404f8634959f0c9c081880700862baa55cc01f003a005c15e883100c51eb656f85590f59251e7098946956725046378c831b022b5c3728cf30cfa0d1c4848d56946f121461c490f8e5e243a513cc97060d258659983d919f124ce4db82d691bf385433c45b58f5e16d2436cb0918a921061db8ab28e7b348456e40cb8196322a364c86d15cd19ee2ad8b608b67159402b84890b65196e43e884086632f54198464f837a1cf456c45f59df2289c77d45f3965a1b2456e830515bd035606a864f157113de56f834f16550b9663082e50fb1138612a8d4319e9130e22f8d28824f049c1bc44bf863a16b42468b78886f2b8c113888302d610da231c6e518822ffa12dc27f04b5118604f8ca4880f341c5c4437b92a22ffa18bcc1f139a0b965d88e28850f0a1c5ad837a85c3122432d4295813e0a5204ec05305c9020604e83b70101097e57089230be504b60bf84f68093173c02440d1809a0e12024c587063a127c68180d10c0215642038d1f025a097c02486a701920c742ac849f1a060344300834f090201042e485c5029a25a41598462825b1234026809f069e0e1402f8397025a0b0c16882e084bf0c7424f8d0301a218042d68b151296062c56c88590bea0d3c2ac8d3509022ca40208ad700921a9c06484e115c2338456d88df11c20b742e485c50b32053407e846108be2b7439482e710f60c5c4b0867b044d012656b85ad162a2b6442c8d35104220c42cc8c57046a0af42ac85ad162a2b642fa834f1a6a127c4a5818b063a340c06886010902338456d88df11c2216459482dd1a3e097c15e85590b5a2c5456c834f093e0c7468180d10c02120416e89330062012456b83850b86022402f80bf0205097e570867b05be089c18b84bf0986097c2e485c5167602fc23a404180822ef233dc04915ae0e143a58749071a19ea2fac4530d7616b458a8ad910b234d43468821172e08d43e187c10fa215642d686bb063a127c68180d10c02101c3fc8b8f1a3e120467089d9173e26942368a370bea02245528ae0946f0af4360827d0b920b841cb804d0709270e24f8559067628da3c4c0c9143109ae11a8ab4828b0a8412b40d1812e16b42ac831d093e101c16e8d1f09020344240834f012e005c2d6849f1296062c58a8ad9063a340c2ac87f91a3e270c04185cf1a6a262c2e585c90b8a2b9c56b878918ce05342f580b7068a0acc13588da81a3172456784810846051420a80d105bd2b3e17080bf02850b862e28af084d709ac17040d181a22b3a312c18d031e1f0c58743a38c4a0e8c56e437f850218041bf4beb85aa0b244104b458b1e2faa592c13b19f9286e571849f09b1264604f88a3168a2642147c23505aa30ba12ac28f18262d3c59286e081f7093c12a80fa8f471e8c50d4d29807621d21dec0890779323e11d80110932323a685cb1f04362ffa395cc3b16ee16f21cacd0b072a1caa693ccf302310c46240801b062210423bdccf30ef504de166809f017e04da685cadf067234b24a2cae1076225124a4c4af0632))) (q (q (ReplayFast.packedGroup 6 0x156c4f889f30b9e17142e483cb044e03a40a882f107ce05740de86cb0a6a27dc1b5892d0f7e14242d78a89058209921b5cad7176e183c5c941a395ae1ebc5db8b9303462872132c26509ce312465f41bd837a1494389836a82f71dac0bd46e7859a02fc57085cb15ce022422e80650f5e29fc51f81870ab627c44f984b30b9e114422586e70b5a2a140748aff151228bc13241d595be277427141a79696069c0ea46e795ce019449388dc8d532b9c54b8d468013292400440739c2601cc732453f8d76215444744cb950a1b9a201cae70f5e34021a4cad70c3622aa160c06911a10a7629f853084cb1d44642822a84972b1c13288a082b72b7417f834880cb2b942e7806482af246c35440658e662b8422e83b115ae2b944e587af00ca12b44ed8c4a80cb272c572855b15ae1ccc57083b108ba0b0404485ad0b921714544813100ca2b745af8c671476055c3978737167a20c433b81870f5e056c56e82cd0ba63014265415b82b60324062829d131a188c265415b88ae11d420183f316760f940ad824b10cd132e66b888c80cb319c397873715c61c2453f8ae1030e16b43d784cb127e1acc163891900ca30da098c2cd013e02fc09842c195ca16b45448b5f0b8a1ccc570845d0762156c2e48ad7030e272c47885550aa227ac63387370e5e28ec48c84b9096e0b041f1473395ae2b944e587af0e66127c57181dd09591cce4e58ad70e66077457285ad15122a0c2e488310f5e172c2e28771176a14243ea81730e6a329c16687eb013e04c6242832102611f563848a8310621ebc42186670f9e1f543cf473395ae272c57285ad15122b8c05f89ed09f6061c2aa855b11e203b454185c90b8a2d7c633814d0e6e1ccc39a872f14761fe44da84b9096e2b74081c0bf0ab6172433b818717ca011c3188b3f0bd6025c04180b7084610bc1a2886b13360acc011866f020527b61668be88cf7127c2d6831509fa19ea4f5c3b118c9278e0058d648d1f1ce434744cb8e1229fc4c68c670d661cdc49f84cb0941276e4d08c9293a7382456e8adf1c3e1a5461f45d184560c542e849cb95ca172c57349b998de0ca21bdc37b163d2646709807285130e641d482888eff18fc3bf493f95c628e43998735127d1fe629d84a08f3f0b344c8479b8f361e7c3fc478b8c9225ec3c545f5957a17d45794985813e12144e9496188be2e423c5c78b0f21257e70f8adf146220da180c097083a0c02263c0bf146d12d625a84c69107220c46a4953894a2dca218c04b08620422499c3c3078e1fb20f1ce151c52078a47fcc5d11fd245e1d884850ad90a166b682851ad517ce010801f01a906760c981950be5066e0cd819d0be5242e00b801901a923765728ae714fe1ebc30f85030ee227cc542487595ce142425685af01d921b6573892d1a01211e2a88630906f307c62e83168ffb2f1c56e47f99682086a268c4d106d51fd61a082268de31bc46af47e78cce245c4cd472b8f523992393c7af15cd04ae6ab812a8de319a4679469b98022f1233cc9d1173e2ac232dcc0b12e90176358805c8c8f0324156881e838b28c40e243179c260c5a095cc010255182e6008c3a862f25cc18b45ab8de230ca2d3c931108508ce11985a68a8b005c3fa451f9162196a02ec927126500f64ed8008806f00dc02e8570805b00b401e857088db2b646ae40f3859a31b2077c0ef01e61b0222dcae30c02286a21ec8370c8d0e1e56c87850d350dd66ab85bd18490c4e62082e590b2320a12dc6590bce24246a042059c122fda0e2cc1f12be27320dfc5bd13d5037e3728c010dca360406f89091aae04ae6af81018b7a2dda06fcd410e5500ae4368ac080532f744c28b74801b06fc3278205001a06ec56c849b104a0b540138025890a2f8a006c1bb15b22b5c0df8ae70c9e081424d8bd70052009c012802b047608d429787af020204ac0068add13e224bc2ac81c513c6037c1c3831309120e120e2cd191705037e1ec813f027a2ccc2cf85ab1396166c5dd8a0501be0aec1b6400d8022003c006887104b622e44f8892f0389096e18f8559091a189a0e2c8790cb6052425f825a825706fc6c08ae70f5e06ec6838cf315b2193c102849b1906310456b86e5056e350c6008d410e562f5c2de8d5717fe2c7c70a8e1f1c520dd411d81bb15b22b9c0808adf0a5e22f4327820513e224bc43c812b1c1621c404f85ad0292096c2428cb2825706fc6c08ae70f5e06ec6838cf315b2193c102849b1906310456b86e5056e350c6008d410e562f5c2de8d5717fe2c7c70a8e1f1c521e8432c8c1912e625d411d810115be14bc45e8f0713da1f2c17282351e5200a40138025038a2e0c24282d5013e04aa0e2cc6f13c604ec51381391cce39fc3f389410b7a355c2d68b3301aa2ebc3d881c506c60da47388b231cb90dd60f1895284b73454570414995ae28e458387b7195608da080c1bf15ae06ec56c8ae7040a193c24d823b0a5e24bc0148027004a00ac0808375087a2b7c45e81490d6226c45c189a505aa124446e414995ce06fc327802b004a009c0148ad719e606ec56c8d07040a360415b8d430f422f5c32c8c1913da1ebc24d8c8318821b946008d410e561f2c2de8d5717fe2c7c70a897305ca040470586790f5225d45718f2918de278c0a48a27027604e472d8e671cfe1f9c571851f1dba3bac783825a887b) (ReplayFast.packedGroup 6 0x24363d48e6691ff302c733475d857a0abc40f41f585aa07d43ae480190021b2a138c99b04e123f600783c7191d088e01082228cc7198c641894103450a1e1438ade88df003c237436b83120daa46ec3530ce1236660c8a6f0ce123266188b2c8d0b19ac342457b8af608a21f7cc0d0c810a6e5708ad70c2e20e4397829b07dd18865738a71151e188245ec17f144122ae1b4841f06c1225e28f890c911b12042dc43f987f226ac4d2474395ce24ac4f889c48663005c19842718e861d1a068c8bd164502be18e8c0d0792034411540ab82fe02ac0578270910b007400c817d1611211e311884691072b640be8c850989211e2f58846886310c456c487590a22bca436c46f090a027c0db486b9ce2107c460457b8e3215ea41bcae7106e1c0a433c41f1869211e04f85ad196d20de5d68508869b0eec1a6470d938e1c321c7cae114fa0e3a3ffc31d19c11bde0d18d5e86ab16b41aa86f7076f06145a14325876e0c92146ce71083e0a323fcc54b1db51c1620f8bec85371e043824213877610da05bc02104260682043c087053610e405b445b95c614ec22d424f9a8233cc12787f88ff70a145bb47f996ee16f23f8cae10762165c3fd87ff04551fae3dc8c2886c739e44858bf483ef07dc1b18e5b083e0d82399cd570b7a1ccc463426b8d6220e41358c628fcf01341c685b88ebb01643ae47e589da2dbc27547d5884e122a3dfcaed1aad1eee1e3891514251cce683873315b10cc6164822d003a007c47e8b3706611e266a088e90852342c14247839c3e2b7c60c87ab106e2ddc142477d865616f23bbc885046d1dc656c876b8d261e2c523875e8ea31cbc5c1473395ae33cc3728c5a8e4b253c46c40fb81f63992325c655044d09d611685ad01a609d432546e39236326a21ec8430879034e16480d30cfd0fbe1ee83ee8d4f2b744438a390b45170635388590b810ee677f83b88b831a0c37185c08dcf153417146cb9c3e2b7c47f83068d533bac3f944e18ac6138234ecae7125e1dc2334cae7152e19a232cc7b30cb11a2644182268cd32454284441d95d2302c5d18e651dfe39e446483b98bb20ee21f3ce5b13a50cd61d08334810b2b84042841d07cd197e17e89948c3f022447545b3890a2d9a0abcc410dc2320c0ab8c6e83c7320c4a0824e81f7078c07d40af815e13922aac17d0a22131227dc969158a28a225bc96312490b6e570810708ce0f9a0a8c42d04a61a4a084c2db046d01a6679825480cb2b94084806515be01ac56b40658212054403286bb15ca01a457184b715ce11543d78d590966187c56e853b0686156c29844b78b962b920a8c06915c62b942ad849f02a10b865738a8f1a8d0b2e16a82cb104905ee05f82e082132b5c0c384b70f5e019441882cd021227a4570806915c62b9434e855b19ae05ea084c10908a20192084cae500d22b8c57081870ab6117442382cd017e04220cece79033a2fd225cc11919e512de57385cb15c907e616a882482073b842d9406595ca01a45718065093e156c56b88310cbe2b8434481870b9e17145af85cb15ce351c35487af122a2a0c3348c670b5e1a7443a8add0e5e28ec544855503f213ec27f84b9096e040a34ec1b90e6e2e2a344cae500d22b8c2ad849f02a119c670f8adf0fa631743ca415191e20542334cad715ca0f2c2e7873718cd197e6268ae480e72b74704807283ef0da474881f686c33a3c1b0460d9a222d3a2ecca990fe116ce54c8ef28ad339fc74a45259cfa1f92273ce7d1d29131e3c187ba86b70d6c3dd43678f060d9a005c00b06cd130e7948776894b3ca42b4437f8bb22b82008c01119a9098e1bf8ae284470064131418d831a088a237c01113090f2e3fc8ae487271f9c57043918d761e221b5c17317910d261c9839086230084188433989862b7210ec3390b65082610e82088323063c0c842c7834619c2160c90f15b108ce1198ae6810308c4040426593862b92127c1a30ef907162528724819b0624066406f8d7e01ba0dec1c512bd068e12a866882f711741d8884682bb0abc1de4137890a04da084c13b009604220a8c09f19ce131a034c06915c904c62b787e28223119422f888881f72b74704899080d301942e58ae70f5e29fc51f89f10b9e01a407d8689194e2b5a07dc0650b962b9c3d78a7f147e12cc0348d470b5e2a242e285c9026103a618f8bb880d303a403285cb15ce1ebc53f8a3f0ab62d7c25989f313e203ec58c861f12721b2c570845d030e173c56b81a310621c24044898d112e0b1c496865f03fe335c2848875069216bc54484bd016a11bc115870100d20b9c1d883e681f703a403285cb15ce1ebc53f8a3f096617142e48ad710621c2464c886d0a1216bc0988a8881d301942e58ae70f5e29fc51f855b13e227cc2598b5f15ae03a458c861f053a0572074c15d16be01942e58ae70f5e29fc51f84b315ba2b5c373885d059a02fc57080890e1220c422e81870ab627c44f985cf0a8e0a7451d81b5104a2c3c34e83cb01d201dc634815101f6093c021847301fe18343ab811102f5057616680bf15c2172c57380650f5e29fc51f84b315ae0224384883108ba061c2ad89f113e6173c2e285c902ba06d40d1892d0f7e142443a85af15120b04190826482bb01945708b5f0b962b9c3d78a7f147e12cc56e808f10ba0b3405f8ad701121c24418845d030e)) (q (ReplayFast.packedGroup 6 0x24ac5d18ae911820f8c241893917ea06645ba4391957a1ebc5c5419b9db62b8c05580790762396c5b28e9b157a019468385c115ce2b5c56c86e519e621cc3d9872f0cc60f1c56e86df1c1636046418941017e310448788350f461a7460c82d51aae139c0cd8c6f0f56286414a88ef062e0d1c60b872b0bfa0f8c09a4079957a019468385c115ce2b5c56c86e519e621cc3d988310e5e198c05583c70f5e2b9456e86df1c1636043c684551766191c12d89e91212209477584b30b5e2b8c76e8c1919062acc273854b0f2a237c02489470f52387c2fe839115ba2b94571853b0cc602ac0328ad907a60f3c0ad84d5108201e45df43919cb60e443ec8e71090639e41a880290959198e57083b101550e4672d8abd00ca341c67982b715b22b5c3728aad10621cbc2e08ae70f5e2b947058d810f1a27a4559882516f631bc5c682d50cc6037c3c180fb07211a7657387af08ee2882323cae70f5e29a458a86bd145d17061e180aa83a32b6456b872f19e6341c62086e1190631bc0e886170b821dda2b4ce85175e0fb45c7455190d6120a09acac9026912b63f7812481572b940558add08be312a230cac9086f230409ac7ef15d204962618ba313d60c0a055cae5086e284c05585cb15cd02ae0558911157a1ebc25685ad00ca2b6421b809f063a1a04230896b024a0f6456b87af0e5e20c463388350c8e04d221bcae5086e172c573448391de39c45144437957a01946838ad90f1a31bc4c884e10156387c77584371cb62b7436f8e0b1b022b5c67986e5106224245158835145e096c5c6812b15660b5460c819b128e23bc4af87d90bfa120c5718edd0a96172c1c88e711cf215a41a887ef09860c0c252892b174600a60148c3487232a0c3d7891b0a122b8c2a58add0a763b742568e1f15be3bac72d8e0b0d462fb41a887ef09860c0c252892b174630d473c8805068624e45ee8199090a0e445ba448381562af40328ad915ae28bc35e87af14d2246c2e58ca0886f2b942a88ae309062af456e806515b22b5c51780c90aa22b8c29d815b15ba2b8c29d8341010210da2a8cae50aa2172c573455195ae02ac55e806515b21ebc5178ae5123629a435e85cb162902ae57280ab0b962b9a055cadd15c211ac4a6855115ca16b456e846b157a019456c853b093e0d0c2e58b1315ae20d43d182d5090a027c5c888c90d3a02aa4a6cae115c62b742358ae50b96312c55e806515b22b5c34ec7af0d3a29fc5178a690d7a2684635406d929a102c217806d00e2201c2c24385818e34c404f83d9144627da019c033070924565fc875f8fb22e1c5fa415d818e057238bc17f04dd084e5718ae104261dca2bbcae115e615da31bc78b0e2e1d7c31b81c08cdb2bfc022427182722a620ccc915150619b40cc827105ce00ec571824516352c1e27f8d2495e726f43c94acd8d4e31ba560c5cf15c9233657189f111992af62e78ae4805300a47434ab18086269a433cae11cba2fd4433471390621c245da8a070e251ba6467857682131ba40844a29951206541b143ef863a12341f7421991ca340c0bf82189273256c738447793e611da231cad719e6118a319cad90f0a18ca273cd57145204021b1ce711cb62b8446084e706c62ff2471c9391dd6238a554ca470ea5190662286408697186c1a54a998c02127c3188ce319b523a64fc82e28f232b644748a5903821e4400c863705c634dc0c586309513396c18b88ef033b396c57088c109ce06740e04a7198822602200c2af045a100411183d887130e2456b4a6b823a2e8246bcd3d19b51a062ac86808713186c1c4457791ae15dc3c74a379ce2107c5f84a29880e341c56c8ad719e61b9462089ee92a32b74570891b193a17540d4473f95d20f8e5f68b610ad10cf619e8ae4800f1cfc00342db81120f8c2c882da83371f4c3ca85f30336254434d4a1791de285a3c4ce5b0f110df604f8adf091a0df250bc41f1ce2196c4358ae906ee2fd450b47d78fae2d7248cce1f14622462510c0cd161d154e18b856f15921fbc2618303094a24ac2a98ba2943b2fd41bdc5f303360a641bd4a179cf22b0c4ed49ed86ee276e61387f30986276c181428997ea0a2407d49eb925612924edc4a50ff324ac49c87f911c5272e3d78b7c86fb0df456685ec86fb2b7c026837c938f2ba44e1cba312551e2646084e70f12311a005c8d3001526ae3d9800a932301a43d949859a4e1eca05bc171003a006430080b69303182c08042998be6242c14c49759ce2107c48c83050fbd219e402870510cd1bc646087050d461bc22a9cae91182139c3c48552898f355c2de84c69233387c56f89190fbe25ce62e88ee8fd7387c56f8bf90fd51f6646f872a8bfb17f45aa87d88053387c56f8e5b15c230d44198e8511d200a4401493f8f2626043c740fb9c3e03ea2a9c8df0e5639e21c5cadf0aa60e2c1c148ff91de302c5f947eb8cb631743d447b591fe3174486477d97ea317439546f19cba2fd22bdc41f0bf906e632781b90fd50fe625c86f0844b182c3be41fb8f6a15ea073c30f01ce38540fd4217842e08941fc40b78032007405b4011803a003c00849399e0231f2495ceff18f9249670a897289873c1c261452598c214923ecc7d90a4915be2b785248fbf31843ef49198fb21f7a3f1cc610fc517f63ec87e28347068c2fe490f980217f23d4c7a912e9) (ReplayFast.packedGroup 6 0x341c1e78e1f1cb6118c57b87ab183e260456483b911de10722fac31d1a46156434b866a8bbf1cbc56b45dd89661fb22aac9b50211140641d8ab689cf25dc4bc878e88c31384230840689072b8c2a58edd1dd638243ca8af715921fbc2618303094a24ac5d18ae91182274c02443659c12387c7388e5b13a615bc56487ef09860c0c252892b17462ba43fd84828213042456b4135810604e407f4109952a04244de8a91137e1e4c4e08c6f03de3a6c57288531b02017c54b8e711dd62e742d787a3156e223c397882d168e15346a080c90aea291c5198753026a1cb453e80cd0bea28943f687c5096628043408edb090a277c72d82510ab615542ef8d51186104d6523825308e22b8c24f85c50a02139c09a87870eb20d9452387590316148c262436580b218fc0c589f9098a1214625855718560ff41158133183a136a128c5630182320c25c85e71832236468383cf06522bdc4c08ac912be10da09ac49f125231e40c5877f0b65042634a81ef15ca214c6c0805f152a2a4454b8b9d0b5e2b5c3d18ab7111e1cbc41d882d1a820af441c80c90aea31bc2b180c1035604d431f8abb0bce30641b282e710f622043e2871902122b8c24f8edd18de3a6c6c0806b110a178470f822b0bba38243d581f482130b043c3898b02122d1c12887b686cb2adc5718edd10a6223c0648e9b06ca135209acae3156e214c44780c91d3616bc24289df026a0d943f0849f10720af439788530c6e127c39788530e9612ec2738d5118f118de29e80430e922dfc2738c7905c509464e782508bbb2b8c2e2853b158a17240a68a1a8b83117c24f831d0d02120457e86008ad32b8c2cb82ff09ae2cfa26acd810f46350455b883918de158c0608abb0bce3064429888f0d6618fc39786951c121ca4458894f0e32135403588e10c99135670f87ab03ea262c25d87490a7907d62b18d4101820d9c29b87d30a9639c47758885175e1f7c56487ef09860c0c252892b17462ba44608c1f122e396a09acd810f4620e46378c831282121415e872f0b5e0b9c44084ad026a09146158a190f6e07d43f041359a82158c06084b914de179c60c8e090f2a396c571849f0a963b747388eeb0c021a0470f89d3049e04d2256c47308b50d96571849f10720af429d845f08e6116c17d8365045631c442684da8357032402f8b9d0e5a28e444380cd090a277c3cb81ab127a1c920f7c1ef0e5e2b5a220c0bf08ba03fa1d3c9411906093c5f7838d80ca341a12dce1f142d07be5728853152e2a445ce85af103a209455780c9057a2b5c41d882d03de005c00e8083104e04e45bf8add01fe201c02188b30aea15a429387290d42151c2ee82e70d0e286c2428441082507be4298b9d0d1a320c5578c6f128212e46c08d710f422b5c3d18d4114de096c60c824f0f96209441d8a95152220b4450881d0d7a03242ce8ae500be2a5c7388eeb0b5e18dc0f78b9d10a6209415e881d01922abc044838d08ba23aa1c6c0890c6e214c5ce8aaf15ae1e8c41282bd103a0324572822b071a127c2cb860102e2095c14b80a9052213142a7855708ce03fc2e28cce871b18dc115808910a62e745578ad70f462094416883b057a207435e80c90b3a017c571872d10862db424c87bd045216340008a05071a0b9c32383ab0c450e3622e89e483df2b8472d8b6d15c63b7424f83a709aa07cc2b78d81190635c425c87a115ae096c60c84d50a9623041a884ad15ae30d473c8bf5071a2acc683806b164a07bc70f83cb12b90e3646f80fb1c120d3c1c6804d11190e9e24f854b1b02320c6b884b90f422b5c12d8c191dd608ac3008c79049a1a046838791123217020f9c13b1d0a0f3c59281f3151633341d344d5862e13544af8e09091a1f9a331c7d906a20a34256464795ba15d451c870a8c6f214c5ce868d19062abc6378941097236046b887a115ae1e8c6a08a6f04b6306412787cb103a1af42ce8ae500be2a5c73885af0036008448b8429003636046418d7109721e8456b825b18323bac5708e5b16da2bdc5718edd0a96127c30085e10d02341c2e0c95f1566230407d83511cf21fbc61a81248ad3032404188270272201c56e88b30aea1b0a273c3150bc213f447444d592be0c5c19d8e0888c71b84620846198de32246414135890615bc09a43cf8f160f3c349445595c2396c3b5895f15ee11821dcc8c10f160b8c3f0420b91fe0ee202fc5cb15c9001e1ae89ad0956221c51c8a9515222e7465487fd0412010c47a857504162d1c4b4884f104a0504003403380be00ca076c5ad01da2354423425d81120aec2ca825c8537285414d43d38b962b920cfcadf0d2a387c1b081f71006320c0cf8e5c879f0b8c5238636872306f45d88c1e83f3341c2318ad883371afc3044199817e2c5a055c2bd03f101e633180ab0b822b9c1e38abd15ca2b7436f8e0b00ca341c56c8d8115ae33cc372872f106221cc3d980791d360d0c5b283b11cb60e4464180bf188217242e2890f145a2bd441a87a31dd6306425982d509ce1e5450c8295013e251c18b89b3064216bc77c868115be387c0cd88ef0a7615a42fe819915ba2b9433185c115ce02ac1e38abd00ca2b6456b872f10620e447758af5096628b42d785c90b8a20d416a8b650f46027c4d983210d02387c0cd853b0686117c389869f0e2e0f620cccedd15921fbc2618303094a))))) (q (q (q (ReplayFast.packedGroup 6 0x121405f855b1a1201946a088d31b02017c54a8a91173a16bc44285e107b204bc42a898d171614fc62184630db21b7415e882d10763a6c22b896118de1834450846515ba38242f3857518321eac025801716fe27840fa80430e823b7428a889c825f06d40dd8485017e156c2d98cff159607a404d86888213042429f85b3059a2c942e8866b02fa0c6c2798c69013634e2084c05f15c22e7457180cd1db6387c54b8485017e00c456c80651a82234c0058d811dd63a6c22b896108ca2b7470486a70d2a327451c88870a6e31bc3e2853d0fa601a40f186130c36179c4da8c191226260c1b24067821222141e58add0d2a019c29f8c6480cf2b840358e1f00ca35046c083cb1c121284299849f152e16bc2f088850b92121405f855b11a6017c74d8475025e310c63780690bce30643d5804b002e020c04a806703ea1dbc76e83450992133415982568213387c5708a97090a02fc4a0803115b201946a0800b1b02017c7758b9d15c63b6c2db8a7d019a140c25989f3053a042454b8883090a02fc56c8b9d0b5e14fc2d982cd08621742084ce9b08ae2584232866115ba382435389130f2e278434a88870a6e31bc3e3879b0a7a1f4c034893d19e62634641810883df017c259849f160504de1e083c5090a02fc2ad813b0fae2b2c0c183fd09d504be2f083d9090a02fc2d98acb025e174404d88c512a62d32025c3d9090a17440258136835f2b642ad84b1030606d43a6403195ca2d7c01841ab84aa22b44f78d41071a1b820d2cbfd17ce10da018c03115ba382c60a8d8100f2350467982b701822b5c37288730bce30643ca8b9d0a022a5454881ef08be2a5c0d280c9156e20b445082bd10a6129c637820f1d36017c7388eeb03e600c456e8ad703de069457286b30d6e06ac24f84b1095e2b8c0d785ab15c106ae0d286b70d662e740f7803115ba117c0648ad7156e0af442984a70dca33cc439872f00f235041078ae51b02017c2d781ab1302118c6258c33026a330c68383c715c208ac65087788357069435b86b30c7e00c456e8e0b182a360403c8d4119e60adc0608ad70dca21cc2f38c190f2a2e742808a95152207bc22f8a9701922adc41688a1057a214c2538c6f0e5e083c74d8ae500be39c477585af128e06ac0d78ae31dba152c29d86cf007615a42e08e1f03ea11520f9c3a7186604d466189471cb62ebc1158c1f15ee2304574837713b62b0c73c8bf50fb223bc33e8e1f043a341a0d7c72f00be2e7442180cd03f506ae74d8ae11cba348c4ba825a834b2e74429888f15ad00c656b803115ca214c5ce872f18ad04262b187a106be068c60c83650c160b1c1c68d4080632b5c0648ae5034a2b8c24f854b1dba1a544a081ef1d36214c6c0805f152e39c47758a95173a16bc39785010f46129c55b8d4118de0af44168563018207cc5ce8501156e20b42ba80c915ca06945718a97152a2a44018846508ba10ec21f82c5009100c66c087a31a82214c2538c6f0ac603040f781a515c62aec2f38c1914de2e7455b82bd0e5e1b94572854b1dba083c74d805f152e3bac0d581af18960f1c5b283c5078204246618e090f2a09441b2860b027625a40188cf3123a341c23141f39906121425c89df0bce2b8472d8c1903e62a5c0f78ae5019212144ef8b9d0a02214c2538c6f0f46350474d805f152a36042b180c114de179c60c845f1c121e5472d8ae10e5e2b8c2a58edd10a639c4775820b15c601ac16087910905082e1b28cf303c507ce5d5810903e609446618e1f11b2274c7048af711822b24574824f1746082a162cae10c7e16bc36c86dd013e298443284e3148e2fec5a34251863a1564020803312d106be54b81ef15c62e7455b82bd03561404416857515ca127c76e8e9b00be16bc044859711d62cfc084856905ce24d426a41ab95c2187c3f841a583de2b940d2845d0762312a0d2c1a50e5e2b5a0d2cad715c2069412881ab027607bc51c8b9d0a0229f45728a95152211c44e089bd189625a42a6893300862adc38d882d168e27fc2ba8aa883571cb45ce850103de2b944298c57156e20b42ba81ab136a06bc1624251973a214c60d41a5817e1cb45728853173a223c2aa8109034a0b12107cae510a62e7400c8ad7111e02fc10782510e5a0ee40f78ae508ba0ec462543b995c204242aa81af058909466c08cf115ae33cc43982b70f421e8c6a085e718322e743978853155e31bc55b882d057a007400c8ae50b5e2b8c76e854b093e18040b888851996341c46c84631302094404484e50b2e148c12b80a90c6109465ce85010e5e07bc74d88531b02017c54b8e711dd62a545708e5b04a218fc22a42c582222eaa107cd8119e22b5c6798873056e1e843d18d410bce30645ce8501152a2a4455b882d114229bc15e872f03de02fc4298aaf003a006474d8ae500be2a5c7388eeb0b5e2b74705879507722b740f780bf15ca017c2d7820f1c3e348c6288ccb15c20f1c53e85dc841f2b5c39681ef15ca2a5c3978b9d0b8a17246788cf310e6360415b87a10f46350453785e71832382c3ca8501152a2a4455b882d1142214c5578c6f057a008400e824d1d36017c7388eeb0f56083c56e81ef017e30ca107cae11cb6033460f87c50ade0e9c4778a8917ea2ba473c837713b62b0c0a883cf058a083c1488a1e87732b8c76e845b0a9622145b185c105fe) (q (ReplayFast.packedGroup 6 0x1ee42c5805515b2022404a8057055e0aac502405780aa2b6402b872f15ad015e3dc805515b2167404a8089000e162c4298825057a2814065806d00ae290424c8bd102ee212204ac7b9000e2af41e986990b3a1c1c497893109321f3439c86f480db02a4052825680ab019402a8ae480af16042be88e480ab172c0448561012a015c3dc806d055a032402a80070b36165c2c5850915c612cc4f9849902fa167426280b5059a0802036c0890ac201b402b87b9000e02b40be80550b2216542c584b304da13142d48505179e0b3202ac7b90ac205f402a82bd055e0ad202ac057140a032c03a8929096212bc02a8ad70f720b340538853111d029e65d80a70e6e1d72056c0950f72001c4d08837110a2b8a04acae5012a0324691409595ca015c3dc8561069e173c5cc83bf077631a456b888f059a214c053406d90aa1ee404a806d15ca02340648d2280db0194044806d016602542b287b9015a0f1c66c8ae4816715cc2be8a04815b001c41b870315c612cc47840958f72215403286bb011a02240be8565063a025425985f7098a02c413082ab0a7e2b5a04ac31d0f72215403286bb011a01b4044817d0aca2c7406584f115ca12c4257806d0f722c742b28065011205f4502807500aa14fc56b408d857a0abc4114055854a08e402a4075815a02ca036c31d00ca05f42b2866b09da12cc04488550f72001c2c580cb057a0abc41185d315ca0324691404f82322b6468386e514e1003e55b8ad6800f001c56f8a9709020c742d7806d001e1024091814f15c9003e2d78a97000e2b7c18e8095009e01d4007817916862b9203aca970782001c2d78adf063a02543d68ae4809f2a5c1e080070b5e2b7c18e809502422a5c1d88ae100da001c03a85af009e24cc2cd8a7d15062b8c0b58ae5001e2b7c18e8095090215640a78b43161a3384091808d022e102a090c7ad15c901d60038adf069e2b92036cae5035e16bc54b800715be0c7404a80bf0902013c2ac834f029e2c343148ce115f22d0c48b84f515c20474207806d04560b7c0908075011a102c49981e78b362a0c32241af8b5e2a5c0038adf063a0254572855919960d3c3148af8809f013c5724095878a300a036cadf091a0ac450c822a809f173c0038adf069e16bc54b800715be12cc6658681063a01b40d7804e80db16bc5ce8a97000e297404a81ef14ae2a5456c885315b22b7c2598ccb0ab20c742408ce1045607cc56f84b30d02332c2ac831d0902103c4a5814f087e0ec4570805915b2062c06481f5048634d45d288250bc62ca415e81e700da293443d8887149e15e443041f5878a0f043d641f3903a34d204ac00715be12cc2d78a970d02332c18e809515b206bc027409595ba16bc54b800715be12cc665855903de0c745ce81f5000e12cc2d78a97173a27cc4f880950b9e07ca0facae303fa07d4132880d0c9e214c59a81fa83fb001c56f8b9d04ca07ca0fdcd3510a607ec2e78aae83f7032456e80170b8107d656f8add067608ac2408ce083e7214c607409580f22b7c56e833b1996252c2ac831d09020e0c342838b0192159c1e483c1078a172404a84730c4e1714149840b0566023403a81470bc907be259800715be16bc0f7868115c907be0038adf063a04745728559069e2c32027cadf063a013c0a7405f88ca117402f8ae083d32b8422e89e4808f127c44285e1008d06d611486b50c7502ce0598256835f156c2588a54826f28e447c834a825f39c43da8e7907c62ba41bb89db0137330451b8c5e80cf0cac2de405f95c62b74443899280972b64255872f0dcd011e018822a807f35046b880c1080e179c6838ad915ae33cc3728c410449001e57285cf15ae001c572403186b206ec023400780622b6454b8b9d0b5e02fc24285c90096022422e83b1195e1d844ef853f000e21741a085c5007e2b642ad801902fa06bc11383250136084469c852d098900fe48b83d902122c9441e812e800f2e7454b8485017e012c4ef853f0b5e00c456c800702fa245c59282cc800f2a5c7388add0d2a00c456c80651a8236044698b9d090a02fc02589df0a7e320c6938a6f0bce30647048795083e25041d885af195e019c637824f128e1f7c459876104361174044855b00be00fc15e80ff11d6001c1ec403f80622b640328d411b02234c5ce8a97090a02fc02589df0a7e320c6938a6f0bce3064704879515ba22cc34a83b10b5e1d84657821b08ba022420f89410ab6017c7388c6f049e251c3ef813715b22c9401f82cb0c9e07f209bc007122d04be16a856a82130ec43b080bf148a245a033cadd11662e7429f803115b22a442d78c630d6226dc30e882f0df21cd41668527093233fc5a8870d15c5001e3188ae3000e397456c80651a8234244698c831a4e179c60c894118de093c18b886b1dd600644428c1719e63b6c33e8662809700c456c8ae100d6387c68480651a82234c0058d8100be2a5c77585af00960f1c1e2845107823a6c63481ef00ce263462186b30d6e31bc5ab806915c63b742f3854b0796306446e8cf315ba38241b286e10d2a1eac3058cf703e9019e56c80bf0b660f1409b81af10d9012e2e28b5f00622b64570806b152e156c5ce85af00ce17145af803115b22b840358a970b92121405f855b173a16bc327852d19e604240188ad919e60adc296864f16be2b840358e1f152e) (ReplayFast.packedGroup 6 0x42e4d089a315ae06a460840f78502234445d842f14d903ce04f86ed17c9036e6158c770266036c11540e381c6331a03fc5af001a089c254806700fe17ac07180f709dd02ae00889a313322b5c39486bd15ba28e416c870f010e2b84119801115ba17ec00480070086166435884530b5e26840648ad715c211741d883bd02ba25a436283e5057a0aec15981550832106c35e8843199217242e58503045e188c57881eb14ee2d74006872104a62b64029872f15be209447a820710e9021e2e58b6c80f71ac422f80c9007604ec4b44067845e3242008c0090b962b9c003845f068616bc4d080c90d7a1afc3588153024a01ec570808f00ce0bfc17882f915c617ac42186c90b1a03cc00886230215019e03d8ae10192117c2e58ae70d62054c35f86bd1342050435d80090b962b9c003807b15c2023c35886bf0d7a1724033845f068626840648ad7003e04e4404833101262344008843305760acc0438d3d0a8228ec10980ab1086111c2c683e88283116c42189f50a05042e437822681e7054c1158cc902fe188c0068be115aa043c085826e80f7032422f86bb0b961ac40a986bf0d7a172403389a115ae3284571853b0b8a050415e82af0566072400485cb15ce001c35e86bf134232840a082af057a2b8c29d81250192117c358815300ce16bc56b82fb05e603cc00485cb15ce001c35e86bf1342328457182f305f60504064845f0d62054c033853b04c604942d7823f1666292c1ec822b030a2b5403d40f389ae11f41ec809315aa188c07981c30a89072626c845b115e024c23c8d3915fe070e56c82d50e5e20920a0cae30b8a0494064845f00121ac40a980670b5e209c193816f095a04fc09e858f05f634f4583822a824b032422f85cb0d62054c35f86bd00ce26844cc808901062c445708ca102de08e422d40f189fa053427d40678012172c57380070b5e268425985030b36019c53e8bbb024a12c457084b315ce117c1a180c915ae023c3588af915aa003401a8be1005e04e4085810f15be09bc0c5817f0afe32f40788a8507be21f41b841259342172c25980090a06019c5738a7d15c22eec22f83430b5e032456b83b10b322be40068035090a173c028833318e215b4397825b1049019e24f8ae28013172c0338009134220dc57184510ee5019e004845f1342032456b806715b20494571853b0b961424381859b09661aec358872f02820af4157882509b60b542258aff08fa054e09d8a52828312cc0b7400f855e003a092c9a10b9620da033c009134203242e58c950a1220dc259859b15c61aec358853b09ae331422f83d912d200ec2d9822a801326842e588370012112c35d855b15c603241668aff19d22a6452f404b83be0492004c9a10b9620dc38185091c12268c4cc899d15b209b470f81d71a82076c477804b15ba09b456f86951c3e2b5c67982b71a86341c4d587b315b21b944d085cb106e3b74571850915ce38244d18999133a35042f387c90fa6173c6c086bb0d6230646418c6f15661eac4a08eeb0f520b3c2a5857b0f6a1c141a887ef09860c0c252892b17460a344338a7312861a8c3948209186a23d42de87b11aae214c55b8009168d012e70f8add15be1a547048ad719e60adc6a18d0713561ecc4ce8999134626842848703106e2b640eb8d410bce1f243e981db11de396c5738ae102ae1b94305806713a61eac2fe8edd17ea0f8c1a88ae30d761ac4775854b0fde130c18184a512562e8c14289a10d7e1c0c57386bd0d7614245708a7914e62b6456e89a3133226740648ad7102a204c2428009038629cc0ec893b0452073402588f50e8205040a941c38e52082447a84e906e6153402581cf07fe070c0e48650850b2acc16781de84cf320c6a08add15be1a5470f8e0918de19f4167880510660a141b441df900a337a0edcad715b21b946838cf30d761ac46418c6f12820c3a0ebcadf15ce2b7456b8ac1106a29a45d98a7510a22e5442d880f04ce150c39481db03ae077c26588910df60cbc5a582f70ed21d9c1e8426d9342172c41b8ae3009102ae40480ab15fd05be35880c908be209c0afcae31986135c0af416d82de05b468d426595be15643ff426185aa216414a425b8b5a22f212bc2350f722cca018c0c5006109464a48622802f005c00e801f00c508e62cd896c844b0abc30c421d990612e204ac0950b15086e4358362841f2b7456f86951c3e382473887ab0fbe149420f83e6841732743d389b483f7139c0fd897d0f25080616d8ae083fb173c57241fb89ce24fa0f2cb2101ea1f6a0f0c1e503c21c020f9c42103e507d656e845f044e0cfc01a869e83e70bec19a41ef924e2b9a0d7cae70f7202941da8b2082f3197c570415f8a7611f20a7c7b9000e1422091c6e515b104861f288eb130e26a208bc317183e0a6446340b5914e18e2059c60b00cd00f65248a9b007902b65738007148102960528ae68153307c4e68bb112e5029e2f388d8814b001c533406d95ce1ee4003891b106d015e05480a516010156572805515b22b5c39788530f72315c02b80c91a45015e55e80070f72015c57285cb00aa2b642ce80a715c605c404a84b310a6007400c8089001e2d6c299853909fe2b5c484888f15da01b412b80c911ca0a4414b815f08ce313a053c843126220da007c2bd001d02562cd85970a12169c5714057800e))) (q (q (ReplayFast.packedGroup 6 0x1ee456b8009059a02fc59285b3090a001c51e806d106e2b84497893108ba02242e4888b0b9e171462b83b3044a214c220855b0642019c0c5817d030615fc115844511fa0c940258b0480cf1314259852d042206ba025c2ed044d00e66088ad715c6173c2cc87b90a7e11bc33b891c806f2b5c41c8764805b0524705401199ba2b62004c6bb0b96002457386bf0a5e0044571802d15b20004028891d08a201da016c6b1006e04ec064844312d21214016403780223b74571894119061ac4637800910323604055824f19e60adc08c87a1034630642de8d4115ce1ee46ab877b163e24941b383530f96000c01b845f08ba38245708e5b11be1ea43ec86a302622fb41a8854b009500de0048ae70f7208d401b85ad166500de0088ae3006e2b5c06489a31342002411a86bf0d62204440b800301562b9c297803915c217242f585c5133208ac1ec824511a204d44b489710566010c0338ae1112a21dc4798a5b0b09019e3db862d0eae1d8c2a382d303ce2f04173887b14362b7427c8343028e18ba01cc5c9093e002405585eb0b8a1afc573852f00021ac411a80c9155602242cb808f04560f6407f8067044e212c468843308720acc00689011a7a14c201bcae7001200e452d859b00222b8c35f852f000626841c08315093e2b7c01b889901122c44570816f03222b7201cc01115c6007c00180090b8a2b9c35f852f134626740648381093e17243008adf11320c5468f8cdb0e9e016401c858f13ee12142b84039801206b435f831500222b8c24f8ae70f82266401b808b01122c444e4816f15b900de00186bf00122b9c297801115c60e0456f8899003e18042e4849f0156171411a89a3133a032468f8cdb0e9e016401b859f084e122a01bcc8d13ee11e42b840118012000c0d686bf15ce210c29787c10f7202ac35882351342268c4cc809f002211741d88089010e00dc573884314fa21fc25b8742806f00dc2cd8b2103ca1b141fd8cc8806f0ec422e848515ce1d0c2d789630eaa095c1738085119100465738ae114a229f44ad87428007000c571809f090a1ac435f8009035a26844d189990192172c573852f108600dc22f8153007200dc4d0800315c61afc00481ad0b96004456c8ae7108614bc229809f090a268c4ce83b10b9217140b6807b19ca22943aa82e710fe080429a85bb0c5e0e742a1407b897e2b7a01ccae114a229f443f89c50eaa16bc18f8c0d04ae28d201bc9a100062b8c35f8009035a172c56b8ae70a5e12144d18add035221c41d8831f1421004600480110b962b9a008c2350f72228a001c6bf0012035c0088e5b08a612147388cf3056e320c08c87a112821ac463781a306ce002440c8d8118320d4c5c686bf01922b5c37280df00fe1f2c0018ce90cfe05ec01c80371a0e0b0c1688e1f12be0ce45598bf90ade03ec10d8e791dd630442a487b90f5e1f046ab8d410b9616f42e2807b100210b47048267033e27b203fc0090156110c06484850d7e00242e58ae70a5e17142cc86b10022114c04f89a1133201fc00f85c90b5a180418a85db02da33bc5288427084203d44808a1a80ff2b9c2978001046a17ac03f859b0b1e03645708083027223445e9842f15fe30ac0a1896914a21614168890100460b9c43d8345095213640ac862e81b308ac2d6825681af2b642378be50b960004069c52f15cd02ae1e9872680ff17ac47d806704560f641138c2b004625a2008c009046a117426e86b10f5e2aac0448597010e111436d88d114c5002600486b100fe021c06b85cb0b8a396c57080111c1233cc15b84c718de095463f87c90b7a355c67b81ab06561e5435e80c90d761afc09d8ce90cfe034c0bd8b6d090a2b6468382c305a2360470f89d302023b740168ab311de1eac4b487d90bfa11641f1851706a2012a043c0c908ba1aec09d8969090a00b2004c009000e304203fc9a10d7a01fc06c80890466021c06c83b10112117403f86bd132a17142e585970156127c36d83eb07e60fd420b85c90d761afc5b6816d0a35021e57180db0d7a00444d1899915ae222404340db83d2163435f884281b3035c228807f08a6127c43180111c1233cc15b86b118de09543d083670012172c573800718fe1f246ab8e5b15c21af42de8add01922b5c35d86bf19062db44a084851dba1bdc079832b15b2341c3ca86e508f6251c18b8eeb0092152c56f8e1f0d2a23bc5fa85fd07c60d443f784c3060612944958ba303be0b3c55e8ab28097382456e8eeb00921fbc62c804a81af1af4008810a8157127c2e58ae70b8a114c0088add001216bc4d1899d01922b5c17486bb0956121459380f3151e2a4c4b18ad90092347c5c785430e5e172456f838511ee23d42748b47165d01fe35d807f01ae036406e86bd002200242d78ad7090a027c20a85870b9217140b680ab1a3e2e3c4d740ab92a2111465a810680ff2b5c17386b1001216bc35d812500fe019455e85cb10622b645738ab7106a0b54012809f090a110c22880e30bda0904124862300461a4203fc45100120b9c0558ae30b962b9c00385990d62114c2d780c90886112c35d809f00fe038c2f58067044e036c011896907b2043c0bf826e824b00444d1899915ae1ca435e8add0012268435f8125013e12142cd85af0b2e2b840e38585054e256c0ca824d0bb625fc68e412595c6042c2c688430465) (ReplayFast.packedGroup 6 0x7c00d85c9017e12240298219064215c20d7cad90e5e349c17284608253387c74d87eb17f21f8c56487ef049a24ac5d18ae907c62fd46298e5a824f04a409341239aaa08544b4404f8246013a0d5ce71175e23020d3c34511a104c618b8130833b39c4435819c82d315bc5aa8130820b02242358104813739c456f82cf0f6a39e404d412b95b2341c55940798dca355c6c08d4116ee06fc0d5811918de170c64140659ce2387c4af85510ade0b2a001cae50b96069c0d781691ce22af4393806515b20ac414e8adf00f21a5470f8d0705e62b840e589ab04aa1f4c14c8ae50f66396c6c08ad701e61b94133829304ae243c0958c191462257c292809f1dba39c42e285c9090a000c0b38e9b02a20be20d3c1a715ad06be1798ae1035e076456b41af957a1c9c1798ae102d239c40328ad905620a7456f80790d2a387c68381cb135609543e98c2d05322b9472d8d810a0628b4242825f1dd6001c63785c50b921964194809f1832059c13682030cce098c4cd81af1d3607c44df89bd03c2069c56b41e1953a195c0fd84e902a22a84129812b15ee1624212895f075e33bc460868715d2230c352820513b505a6393806515b20ac414e82f315c230b4572807915be2b4c6a382e1025a256c1538169048208cc0fa894f0cae18f4465416995be01e434a82f315c21a8c72d8abd1b02019468381cb0e4e30b4334865918320a645698d4712b6266c3378c6f065207844af8e1f135609543e98a310fc62b941278e9b1dba2b241708297025a05a46ab8941190633cc1a380fb0e7e0bda158c06515b21cbc56b429995ca019456c88590b960a6456b4255957a360429b82551c1107865708c2d157a1c9c6c08ad31a8e0b843348297025a05a409541cb80ca2b640348d2718de320c15885cb15c9069e0328ad910b60a62048cae1185a1c9c56b883100ca2b64397807915c60244136888703b228e438482030cce2a343e781e10396069a0b4c06515b2233c0b4430395d21a9417b416995c2019456c80790aee26fc0b442ab8cb60aaa17cc8c115922ba417b42f380ca2b6456b82f30526172c57242f79dba2b8c775854b04e10bce57280c918a60024572421f8bb2087a15cce5d15c2107c09840f395ae33cc39780f2837f355c0df41658dc2059462042a5915a07f2133c06504ce2b62111c08904fe2814111898f0571021e67582a5010d0bc604f84850c6907f65bb81fd1b01016e05f845f057a20e430a8cd100b60f62176c88f104208d415e864285d3012457142db95ae33cc15b8d4315b21b9468386e10c161cca0b9c173113e2a7c65842d9990625042df42d388a616b404f8ad70b9e17142e483a304d505762e2849f11ad051e0a3815d0a11004667a82b6800b001400842cb95920882138c7ef04e108863f7822084e3270c1264221938e093210fc92b0499021e04383e082db04ec13841698dd22b820b3c16902ce05b210bc21f0442085a042c1330d56021457342c787a62af43c68ae6849b093406384c2858b0fbc56f405f88be017a0dacb9f036900f642b803c857f08b460242b58b4a16c2048c07901222b9a158cabd13962b9a155c6f110d50a9e1c9807884232af410842a58a1601e214ecabd10550a6655e883515cd0a5e4b78078852b2af45cb4293957a28bc57342918ebe03ea142c91501f509b61b5807884cf2af43d142638e4601e212fc7e900f1095e339807884ab0afc57340b39a8202ca0f5c11904aa320c0f58c6e849f00245c241eb90aa07ac4458c88849b0c0c06384a480ff01fc573424984ae2b9a105c20b15cd015602a8ae6829f053c573407580ea2b9a03dc07b15cd091621e8ae6800f001c573424188ee2b9a11fcd3b15cd08e644b8ae684670e3c57342258f762b9a02ec05d15cd084e28f8ae6842316d457342078c4a2b9a100c25f15cd07fe5768ae683eb2edc57341eb8abe2b9a0f3c5fb15cd079638f8ae683bb1f4457341db9ab22b9a0c6c18d15cd07660ee8ae683af30f457341cf995a2b9a0e6c7a515cd07265d58ae6838f12ac57341c399022b9a0dccc9d15cd06be3cb8ae6835b244c57341a98e5a2b9a0d1caa515cd067e4388ae6832326d45734183931a2b9a0bec91f15cd05d637c8ae682df1984573415f8bae2b9a0aeca8f15cd05664978ae682ab27c4573414794e62b9a0a1c92315cd05064988ae6826724b4573412d95262b9a092c7c315cd04864908ae6821f246c573410b93e62b9a083c7c115cd04062b18c7f1ace138406080651a8103d659983d9013e17ac115885f18f62ad2079c31308c5038e2ac831d0c0204b206fc34308be217406ec2df1721036e04482ff167e05c442440d98b2e0bfc5558b3e81af2bfc55c8bea818f172c57240ab95ba28e430d853c812b2b84044851d0b86021e5028120810b1f0c32e404f90e6341c56c8d81009e2604641885908c501fe67981191a82341c620860b15b22b5c46385bf03f21efc637407b8f72214c40e4077830a07d203acae31472134a033cabf0321012e239815e80731e7c6088ad7009600e42e687b90a7d00e6608804b037200e4003806500122b5c3dc885500da14fc41b808d15c2031c1e3899f125e24c422e80891a5e222c6758a7b02ea15fc396809503160dfc50280750ab60a940ff404b8072304400387b900960f1c1e188368097114c60880390b96)) (q (ReplayFast.packedGroup 6 0x2b9402487eb1c3e2fe41298adf02f202541bb886b03f611741ab8453017e2e143da8a0f15ba382c1af80350c4509d6120827500722b6457280491c3e341c071829101120b3c29d845f068208c4705815b0c4600e456c8d0701c60a440bc8ad70e5e2f741af85f3121617bc5d382d5054509d63da823f135a221c5c281d70d2a22cc1188e71190638244498e79128231bc0fb423f80722b640bc8ad715ca2b7429d834102b6188c11f85ad0e5e1f741cd423f8b32089a118cae50682012456f85ad01c602240bc803915b22b5c3978095039a0ec42488599017e2bac02d80248433173c57240239cb600e468380e31a82002c4698cf3056e2b6456b86e5155a179c04a806d0b7a355c456832b06a6097c0bc810f15ca08fc56f8e1f0ce2008c0e381e7147229b45c281d7039a1a544598e71190612444eb81570b8a172405f809f0b5a03dc4a0807f02ce176c4af816902a20b2413a402382f200e456c8ad70e5e2b9456e853b08be086411a82bf045a08c4117835905420a3c63183db0045086604a8add08be2b94036809f04320d0c56e4219817e01da0a8c5ad1cb6127c2de872f0dca35046c08789004a0af4416883902a231bc567814d043100962d686ff10420924130871c804702fc56e825b004a195436780230c4501de56e86550b322b942e285ad0a7605e401c8ad915ae1cbc2e482d30746054c139807701e90d7e2d6803915b21cbc5ee85f3121603d217acadd08be2b9429d849f058e0d0c45442c795ca171c2ab885f0a520e8a148cad70dca35046c080f306e907460718ae5012a043c036825f00722b6456b86e51a8215740e883750b9e360211fcae5009107a614287d91c422e14705417980122b920a2cd570b7a039c0fd8d570b7a012456f86cb0f69038e57280030091025604a8adf00922b9204acae100722b6456b872f0b2e2b9404a82c70d6220e424283b1150202fc2e78145104102560f48b631c122b8420f80391a0e02546418d2713722b6456b86e5130a243c34d89ab0f921e5472e8c6f1282355c679847b02620c5c05f8ae508ba05e42008d8102561f6446f80e31a82012400140e383f62b8422e81790b7a355c5b18add0d2a382401c8ad915ae1b9404a8941190639746838ae5060e219c4028377047e127c2d68ae11282320c72e88ab1c3e26240bd80e3045508fe7758240828b09842f58144833700e456c819b0426034a06bc0bf0b2e0e040bd848901ae08aa10ccc8318822ffc58f894101ce08641488e7884333bac4a08c83186a0ddc120836110061b2c0bd821883d300e456c8ad70e5e2b9400485cf00f502565708597011207a401c8ad915ca2b5c397851d0d760a4c570845d10b2165c04482f5047e0ec404a803915b2216435d8ae515ae1cbc11a8c56812b173c04a423f8186308411a8b5283df27540f7803915b21ae45b588b9047d0d6611a822d111d0d2e2f58ca2860316b41d88300828b2b8422e80890b2e25140b8814511f500c60188be4807300e427b8ae4807300e45724335866a38820e1c1c318dd00be0878b69005d0d1e00f801b15c60bec22d402f878e043c676400d801a00ba00bc2af055a08b400b8bde868b1df4492839103f50cfe41c872f10410ce632d8252866b08e470543339a82287414241018002023c11340c79ace04040608c6f1ae2170c6414085818e02120e4c0c70391051e063814680ff031c03f432f818e276a0f5c0c703d5024606380908493031c124420b818e082a02ac0c700a9029606380a480db031c036414f818e053a03ac0c700e901ee063807a848b031c1224007818e001a0abc0c702ae2b9a097c0c7025d069606381a48653031c4668ae681a3031c0688ae6864f031c2a94325818e276a11fc0c7047d0c86063895115cd0c6e06386208473031c11c4313818e1d0a187c0c7106d0be606386e315cd0896063822485e7031c201405d818e0172172c0c716462b9a006c0c700190b860638b148427031c1094211818e0842103c0c7040d0806063820083ff031c0ff41e7818e079a0f2c0c703c9077606381dc83b7031c0ed41b3818e06ca0c6c0c703190b2e0638a3c8583031c68240cd818e0332158c0c716d9075e06381d6815b031c05642ab818e1b5a153c0c7147d0a7606389c4839f031c0e741cd818e07320e3c0c7038d0a6e0638b568533031c57d41c3818e070a0dcc0c7037106b606381ac8353031c0d441a3818e068a0cfc0c7033d0a4e06382928323031c0c84183818e060a0bec0c702f905d606381748407031c101416f818e05ba14bc0c7094e2b9a0afc0c702bd09b6063851881a7031c0694159818e05620aac0c702a907be06381ee8287031c0a14141818e0502099c0c7026504b6063812c84cf031c2474125818e0492131c0c715a504860638120821f031c087410b818e042a12fc0c715dd0966063850884af031c2814107818e041a12ac0c70e4d094e2fe82b882ef35046ab85bd054905260c98ad714721cbc0cb8389029205dc12c403795ae28e4397829b006d093e167802a8483309c3f987f9049908ce7388ae11cb62ff457b42159c3e2b7c56e8e090d2a23bc155410382061aa4471824c83830b040e0879114921d6a102c2fb09fa137a0fdc3e30e0a2b820facd410cb60dec3d4404d872e013423f849483c313d43358a6b070507662448bd88397) (ReplayFast.packedGroup 6 0xadc56c8ad70dca2ab42f3872f012a2b9400b8e5b00ba2b747058c1500b60afc03b86a308be2af46c0804f00f6018460c87cb062e1f6409881fb06a20bdc0ef8049017e387c1af407780ba2b745728095021e016c1a182bf01c600e456c8ad70e5e147429d8e0b002e127c01181790092117c05582ad11520b1c0ff8077029d02ae70f8e711cb63b746a08d0711a633cc15b8ad915ae1b9455685e70e5e360402780611832029c18b87d90aa205a473c835100520bda03bc59b0095016e02e8add15ca008c1a3817900722b6456b872f00ee038c01c8ad915ae1b944a085bd190601fc00b8e5b02f20254683805b03d22af4030405b8156025402e8add1c16305401c80e3190600fc3ca80171cb62b6456b86e5128216f403f831702d22b940118347093e3b740bc872f03f602fc1a882f703be117c02482d3090a166432a85cf1c3e04ac025802500f60d7c123805a80ef027c22f80bf0686173c24280bb00f601da030cad70e5e0182055c09500ba382c60a803901c6320c01f8795002e396c56c8ad70dca25042de807f062e05a40118edd02f21cbc6798d411a0e0af4157875d0c32057c6c081251aae0a443ec81fb06a20bdc0ef8907060e19e4637405d82f200e456c8ad70e5e025408789ad00ba02544d680171cb6038c2de80231dba05e46a080391a0e234c67982b715b22b5c3728aad0bce002c0878ae50be60e04214834701562b7c70f8e0919060b5c3e48941007e01fc73887d313a6246447788c117ea035a02ec05d057a0abc3ae815f024a175405f89a50922009202ec09502f2036c0eb805d15bd036e0718ae50b8a2b5c04a81c7135a005c72d85bd004605e401c8ad90dca043c64189410b9200fc03f80db05ae073434a8e71090a275c024809f1c3e257c0b380bb01ca0f6409f816d02e2153c2c140e59a0e350400588d319e60adc56c8ad70dca2ab42f38c83007e0d4c3e58e5b0ade310405f8edd0e5e34c44d985711b0201ec01282d500b2355c148882d0ee21e2414280d681b72b940248ade81af0d4473c8c3505ed02ee2cc80bf0e5e08bc1ac828f036e096c336406180f60a4202ec04915c9005e0bc803915b22b5c39780e316562b5c07280db107202ec05f817900722b643978ae5002e02fc25180d701de076200bcadf028a039406d845d00c2038c2cb808902f22b5c04a867900ba05d400b8adc828b2e04242802481df014c31140e588ba165c044801b00420bf436d40db8072038c56c8ad7017602fc22e8597011205e4397809515ca100417682d501b60a8455580d716e22b7c5c2823e81b7165c044880911d60d2c11540bb88ba038c044817900722b6456b872f10b214741ac80ab174e086464480bf11d502ae011809515ca0e041a38adf03b62b72030c45d02f200e456c8ad70e5e04943ae859701122b9424f80230b9202fc55e82070dfe110440488eb017604f409f8b5b02e224041ec843504e9008e071809500da16f46a080391a0e234c67982b715b22b5c3728aad0bce355c456832b02f2008c0308add1c1226b451c888701562b9402440ab95be387c2d180ab170a075c3d58c6f19060a944a088ef0a421ea410d82cf121a077c1468e5a80c32b94024809500c2221c56b8a3901c6079c0e389ad0072341c6a0800b11a633cc15b8ad90dca2ab42f3806d0b7a355c456832b06a6097c0bc810f15ca2b7c70f8671170a075c0e688b302ae1a54738849113ae0a942e280bf0b9216b404f80f70b9e28c40b3829104622fe43f585850672176c0a8406195ca14ec01180e3012a01b42de8d410072341c4698cf3056e2b6456b86e5155a179c6ab88ad065605e43978e0b00c208d415f822d18c61bfc64189b91b02013c1488c6f1282251c46f830703ea24340a281df1cb6165c58980da80c32b941a18ae50092038c04a806d1c1600e456c8ad70e5e33cc6a08e1f00c223bc17a804e80c300e456c80e315ae02540368ae50a7603940308adf08be033c70585bd1a82341c4698cf3056e1b9455685e71aae22b41958e1f0f56196c07781fb05ea2fd411f8e5a81df038c04a803915b22b5c70f8ae50a7603940308adf08be033c011815d1c1614ec5ee87b503be396c58980d8819f23ec397890b01aa0e942f58ab90f0217943b184d080c3133c0728ae50a76117c14580490072038c6a0809500da133c5ed85eb01de31bc16d862f0b2e396c2c784c11662164c70580230b7a341c4698cf3056e2b6456b86e5155a179c6ab88ad06562b9456f8e1f11de057407d834503be2f7403085c9158d01862f582b311b6068403080cf10d1057604a806d01c600e46838ad905ea0a42072ce0b15ca14ec011849f01c6025403685bd1a8200e468388d319e60adc56c8ad70dca2ab42f38d57115a0cac2f9838109fa10a417d8adf1c3e1eac0b585970b1e396c60f834317b618bc07283a119b6057413e80ef18de0b6c4778bf503f630d40ef8e7917ba0744738416b81c62b9422f82fb09fa14ec24f820502d617141a18bdb0c5e180c1b7803501ca0e8466d855704ea323403e86fc84eb167c2454023843200e456c8d0701c6025403682911a822b5c3978cf3009e36040118eeb0b7a355c0bc86e515ca012456f8e1f17f209d407185bd1a8200e468388d319e60adc56c8ad70dca2ab42f38d57115a0cac397804f0522249400583530f96)))) (q (q (ReplayFast.packedGroup 6 0x5c5718ae515c2097c2d689b1093a02fc2e785db0049000656b801700722b6402e80d304aa099c2de8d071a82234c6b38d5719e60adc6a188ad06561b940108941190601fc02d8e0b128e2b744f183530f963b6c57285210f52094c03783510b32173c6c083070f6a01d40068001044e16b41db40759ce239e402d8add15ca099c01085cf1b02121405f8e0b1282320c01c8ad915ae1b9467982550b7a355c6a080171db6341c2d682490052022448b810904c21d42014ce1f060e14847388e5b0052200c081836103ee242c5d7406f843606540ce405d84aa099c2de80391a0e35044698d671aae2b5c67982b71a8622b41958ad90dca00844a08c8300fe016c705894715ba278c1a987cb0e5e041c0928235002e3b6c572823b0d7e017456f8e1f173e2a8c5e5826911de117c63780430a421fac129806f06a201d401c8ad915ae1cbc35f8125020e017456f8b9f04d2008402d8add1546117c12a80bf02a60a7c5728d071a82099c6ab85bd19e61b946418e0b128201fc70f88ef18de234c6b382b71a8622b419589470a421fac03780171db63bac5718be713c60d4c3e5825306a21fbc126892b174630d45e5804319f204e411a85cf0b5a36041af82490f6a03543d84075813e39c46ab89410b7a31bc2908adf1db602fc2cc85cf02a6360451387b51cf201d424280bf0bd22fac302407595c2396c0148bfd10060d84081406f928214840fd890d00ea289a02ec6bf04aa099c2de80391a0e35044698d671aae2b5c67982b71a8622b41958ad90dca00844a08c8300fe016c705894715ba041c0928ae5060a01bc5cf8aa318de148446f865b00ba07ec48683070b9e360202ec25504ce16f401c8d071a82234c6b38d5715ae33cc15b8d43115a0cac56c86e500422504641807f00b6382c4a389e306a61f2c56e83050d7e0494083806f173e2a8c637852111be0ce43978bcb0086117c31e826915ca0cec0c480171db60d4403d817b19f23bac14f813d027e172402e80771cb6022439e817307b20aec124859f06d901ee12a82670b7a00e46838d4111a6359c6ab8ad719e60adc6a188ad06562b6437280211282320c03f805b1c16251c4f183530f962b7418286bf024a041c0378b9f154631bc29088df0672005c76d83510e5e09a4572833b1ce2123425f8e5b0b5a2fd473c855904923bac02e8e87085202ba03bc94117ea201418380758b9e3602037c05b15ba1afc133803915ae2b64397823515ca018e246833b0ab231142d6831d154e09941be8cb90716046c07a82d105862344215846880b700e456b8ad915ca016c35f860900de2b7c02c834f1751016e56b8107024a005c5718ae504da080c069819f00b62b7c0318125020e005c57182030042016c069819f04da00e412a8ad9046a2b9403a848d15bd01d656f84bf0ab20c7c571887d00022b5c51c834f02f6023c58686270962061444d84f1056a04742cd85eb029217945e181e480c72b84190825f0b5a0cec622829d14da09244aa82c480bb3b6c5718c3517461fcc126892b02f62f9a02dc01715c6034c0cf831f10fa0494101810704da175456b819b10f2027c2d6805b090a22da02dcae314722b8412f89ad03a604dc0d682368043017456f801715c6008401c8ad9024a041c2ea8ad7016a21f40aa8a3903ce1cbc28e86bb046a2b942ac806300ea068c4d6834f131e124402d8265072a17aa031c235002e2b8c010803915b2049408385d515ae02d443e815504aa1cbc28e8ae10446017456f8ae50ab2018c0f78125020e00842ea801715c600e456c8ad7016a0554572805d15be0d3c570845d033e0c7c0f3872f0a3a08d403b8113088101de1bc8287090e113422380870b2a279c1a4898e80c72b9456f834f06220c04240826504550176010801715c600e456c8125020e175456b80b5033e0c7c43e815502b209540f3872f0a3a1aec11a81d71a2634cc11c8ae108ca0ec4111809f0b5a22dc206844d0ed900865728add0686017413f828100f6017400b8ae304ce0084570810f0b5a097c56e803915b22b5c397851d020e04945cf845f013e0be403b849b00c6062c1378337090a02fc08a85eb01fa1854021863901a221fc2ed8a6480f72b7c1e4831d0ab212041c140778b9e2b9202ec01700422b84572803915b22b5c083812500ba062c03b8b9f00c6173c515407784ce2b7c5728559063a2b741a18235013e049c1eb406395b2216439782e309761d143a483290c71017613385ad046a027c139402184aa00e456b8add00ba0064010827f15b21cbc28e823500ae099c11a8063021a045413c406399f611ac044803915b22b5c39782c9023e185424d405d95ba11ac01c8ad915ae1cbc28e8ae500f60cec02e873d07b211ac044810501f20ab42e1405d80f62b9412a826700722b5c56e805d046a2b64397851d00762b7423580890c0e311411585eb00c62344049825d07ae10cc1ea82c305a2028a02ec035008600e456c8ad70e5e1474083812515ca06d402e807680f72b7401c8ad915ae1cbc28e8107024a2b9456f807b008600d40da805d00ed01ee01c8ad915ae2b9403d85cf0b8501ee01c8ad915ba11ac0448ad70e5e147434840778112099c11a81010882061408a832280bb173c2e1405b95be156418e85fe80472ce46c0401780463b740bc80e31a8200e468388d319e6) (q (ReplayFast.packedGroup 6 0x348c5724057817e014c0e581d880ab239c0b780dc809b0b7416f404395ca010c0248ae28087010c16a82c9059a2b6456b8001017e348c397833f009a041c5d2404d8d5a2b840c88ae104be1b1c3668bcc80872b9405f809d069e156401d84b105b900ee00080bf013e03740758d528073000474d402f84060ba2014c5990c9500962d087d48043310437081c31905005e000845f17220f1c1874015817e07240e7819115ba22d4088400d9c16237a004c45f079603c40f684c4800b0af415788208003000400b8ae300722b640028007061e002400b8ae300020014003830f028200e456c81590e720f1c165806d15c2003c429802f00421afc2ce88bf179620a405e80430da6206c2d68d0c801300ec1364005805e0084000801715c600e456c8ae5000a08ec35f873b117e2f2c3ae8043180e0024570805b021e06cc22f830f096616bc0068691010601f40f385c906860cdc67c86d1045604f434f8541050609dc00a82eb0df90036010803915b21abc56b4009800a00e456c802100121abc56b40098112001435f803915b21cec0008021117e2f2c021875d08ba1a42002c009000a016c0028ae1005e0004004804d00722b6456b872f0eba005c57182b100aa0084087845f066e02fc09a822b0852035460385bd1a0e35044698d671aae31bc03488ad0656002c1a98941004a1f2c3728cf3061e396c76d8ae500c626b470581310b9e015c6c080610eea00344cb88df190606341a2807712ca0d440144063800a2b840178001001200e456c8ad70e5e1d7400b8ae305620154087845f066e02fc09a822b180e0c3c031808b132e015a031c5af065a17e40508959090a176a02dc01715c60004570810f061e097c010803915b22b7445989ad110e29b40f88ad7126e071c1048b5080af2b941a1801715c600040028ae1021e0c3c2d782b1047a06cc259809f04de0614186822680ab000400b8ae315c206cc12f810f00722b644d88665040206c41e68ad71412280c3db872f10721c52002c0090002005c571803915b22b94002804d12820092002c0050562117402a8ad70e5e173c1034055802e2b8c000810f061e16bc11e808900722b6456b872f0eba301c348804300ae0224572809f00aa06141374005809a00e46838ad9000a0a442e78ae480af008400b8ae315ba22cc51c86ea80ab0eac3fa40058072000456c8ae5000a2b5c39785cf18c5001672e804d001235044698d671aae16f4005802118de01a4456832b06a624943e580a90572015c6418021009a02242de8d4111a6359c6ab8c6f00d222b41958925015200bc00b8edb00aa16b40024057804201346a0802f0002005c76d80391a0e2b64572845d1dd6397449280a918de250404485bd017e2b5c67986e50e5e1d7440488eb01aa08ac60b8057068a039c2e78d8080af25042de83510fde09344958ba30b9e36040738867060e356c7044005800200e456c8859011a008422e863f13b2022401780bf08822b5c669811507b21cbc1ac86530d06001202ace71097e21ac20f85ad01f60d441468e7902060d844018109059d00260048ae4809b005c571800300b6013435f86bd05e612fa026c03915b20a4c56b402f80722b64017804d005e000c00b8ae30d7e1af40ee82e0809b0a4c56b402f80722b64017800915c900be12d802f00722b6404f827f021e2b840ac81410e7200043ae881d045a015c2d682a904f500ee0d48ad6805f00ec01c8ad904b600ba01dc00915c900be00b8ae300020c3c00385af16660d6456b402180762b7c5728559005e0084000801715c6077425f830f0b5a12344b1831d033e01340648a85048602041aa87ad095e0782026c09f00022b7c010848d0b5a00ec01c8ad915ca01342e7817b15ae223c12d88c8809b000401c8ad915ca216456b872f18ad00ee0108139186d00be5728009007200840448add08d62b7c5728001002e2b8c56c800d005e015418785af00c631141ec806f15ca2b746228adf001a00bc00b8ae30002015418785af00c60cec010846b04fa0a0c14085eb0c8200ec02684930b8a0db2037c3410c46292c0c282270172026430a8ad10dfd018e0bf8251166501560ee8ade805f00840448add08d62b7c000801715c600e456c800710a60154187814102b200bc39c83d91052355430a405d9586040a02dc017012100865728ae1021e2b7c00b8ae3000206cc1a78559061e16bc259825f00422b742468adf063a03dc0f0402180722b64010801715c22b7c571806d021e2b940008559061e16bc0d9810b019a2a141a7848d09660c740f0833100722b646228ccb07b2027c6038775136500966a0803915b22b5c37285bd00020b6c070807e80431cbc56b400195ca0024133803915ae2b6402d800115ba2b7c397823500c62b92000cae500122b5c00b8ae300722b640928107173e0174069820304da099c02d8add0e5e08d4572845f0002274441f89a5017e173c01081530b5a356c07a4021820e0174136801715c60494101831b042e00e456c8ad70e5e005c57188390daa26ec3a889a710b61532000c05b1c16095401c8ad915ae1b9401089410b7a320c03f8d0715ca000446f85cf00c100062d6800118de0094242803915b2027c56b872f15ca0ec417880bf0b9e1d44135826104fe1c72012c10700ba09b42428ad7107200e456c809f0e5e) (ReplayFast.packedGroup 6 0x6f40b48ac901e60a440228bf901f60d144768e7915d2296402e4017804e2b8c1a1800704ce005a029c00704ce0c3a022c02d0026008c00180391cb62b846ab81bf064e06f470581690d2a2b243c48220804f011429585df15ae173c01388591912117c05f80530002117c2ef8ad70b9e009c42c8c89017e054c625849f030a202c31883ed11a1014e014803502da25a2013c001008a127c2e2834308be121404f8c4b0b9214ac0b38053017e14ac242802702da15c2029c0dd030a202c26283ed115e23440a58630808b19542e28343038a0cf42e4802915ae030c2a78be100b201142e78655038a2b5c1a180c300522f8401a85df08be2164644811312d101160298045090a027c3988601004a0c540f9816715e101162a785c5090a014c022825b016e34da029c09f090a059c0d3404d8b32127c29d82ff009a056c11786fc809b000c1a18a4301b10126000845f0762312a021c02d1ae2030408c85e71832173c6c0404180260adc0208562802300b40084041959a33d2008cd67018e0044060403381d2259a017c1870ab6027c2cc82cd08de066457c80ec805b3504001c0050005008e0028e1e80272b7c002cae50b9e02fc0008ae5000a348c570400580c600140bd8ad910b22b5c2e180570902018c56c872f000a05ec42c8ae5069e01242ac831d002600cc0208107037218ac091401389020124571825f15ca0d3c002817b0ab20c741328033008225a422f8add1472082c3d3894f0406017a006ccf3009d001600280490122008c021806315b201a400983ad1a0e3504469800515c2396c6c0802d078e00bc2f38c19001a06ac60f804d00922b8c12f800704ce0962026c1bf124a0a42006c0691b0235040318d0711a62b940028ae1005a0f1c01785e7183216b418e85590046004c0248ae304be396c56c801d02fe332c27684b30a1e0a7400381bf15ae0a443888345110e0032016c0431425008e026804300263504002805300c6341c46980691b022b6456b8cf301e61b9439781af009e243c5378c190f96018c56c80230c7e2b5c39788590f0e39c472d8ae100922b8c1198af70ade064c0cb863312f6192418b8a49168e00b2029c03915d2012476d8ac9043e3bac5d1404d8086120405f8ae500922b8c0318ad9182e2f9c0418097063a16b42838cef16b210bc03883c702de172430b85c5184603fa021c0010072004c05f80631a82234c0028e5b15c22b94034802315b221646c080491db62b8c1318eeb005e179c5378c1909021664029800712b605bc5cd804d047606fc0358ad7008602a4397805703f6016c57480d317460b943e5816906a2087c470863317cd014e0028ae100922b8c2d6848115ca156413180bf04be0d3c14e84b305ba332c340805500a616e408e80610455010e72d8ae10046018c56c885900922b8c6838ad70522010c02b805a809b156457c804c80d7018c6838ad9124a0a42009c0bf000a2b845728013182e0184572804915c6004c60b80831df23bec28880bf00d2008c0318ad90902025c18e85ad082633bc1e3842f084601c40b785c90b8a143415980ff00dd0186000826300922b8c24088d107e225c40b78b9a802700e40318d071a82002c0348d8111a600145708e5b0026359c60c83531a8a38840248edb15b23bac01781bf037a05a456487ef049a24ac5d18ae903f60a14148402f80c606bc56b401384ce001c0248ae304be2b94011806315b209640a18c950fee00ba002c005018a0182002cae5000a004c0c285ad16850016000800515ca030c69140618002348c572400580022b946918ae5095e0d3c1dd830b069a0b9c18c8d030192018c002802315b221640248ad70e5e084404482a300c2032c2888c7480c32624115400580d62b942ac84b300ea01ac2248ae5063201b4572804915c6018c035806915b200141a784b3089e0c2c18c802302aa042c58c873b01a6156403085af0cd62624115407585ba030a037c5c315ad01b600084110b5a17d2002c06300d62b940248ae309660c64681834f089e0c2c011815502162c6456c885918ae0a5400282350bd62c040588989045501ae0008d2315c901a62e78ae48093012457240638de62b940008ad700d61a5c6918ae080c30c3c099868e80b71fdc1604057824a2d22021c107024a0a1419a87d88047000457280bf1a462b84112800100ae2b8c57280bf1a462b8412f802309660a74000803900ae3b6c57280bf1a462b8472d80431812341c637821d00b6001c0bb8c831ae21e841b38d410bce16f44a08d5707f20cac1a987cb09121dec030839102d22b2456c8599004605ec25884af0f5a2be42e7805315ae33cc1488d8118561b9460b80e7068a2ba42ec824d12563bac5d1405b8002015c57280bf1a46024202bcae5093e008e572802300922b8a011c05b15c208940118d57000e099c1874023808631bc2de894119060fe40fe8cf30b5a018c02d8ae115ca11b405f8c090092341c01180010ab20b741a7845f01ba171402b40239c122b5c37280391db6016c5708e5b0b7a320c6b8804318de08743d0879912822b941fc832b06ce0d4c3e5879d00c20e440b48ac91dd602446a08d2b0fb207ec5748ba300721fcc4a0817b19060904126802b12560c1c0118c1680ab000404f82df00a9018e5728ccb0b5901864928b1f0b9e360202dc001017e))) (q (q (ReplayFast.packedGroup 6 0x14004805b005a004c014802b006602fc7758d0700162b64372802111a633cc15b8d430bce2374013820f0d4e31bc370860b007a1e9c069803b006100f60018001005a008c00280130072016c0108e090f5633cc6838c8305b225042e78c530cea23bc0188d811cb60bbc08b82cf025d00ee004805b000e014c0a182448067004c02d8009005a16f4015802911a62b640c781890242084c458829b004e3bac6ab8d6700822b5c1ae8d4318de22b41958031805a008c0098039000a000c34a8d070016234c6b38e090f921f4c10787ab15b20b6c477865b0aa22ba41bb832f0136173c148402b800a00b402d800d0072008c0018009002600a468388d315b2171456e8e0b15ae117c00883430b9e14ec0d782630d460a646c085e7014e06fc7758d57183223bc0268e5b0b9204c41d18031019a21fc189823512b603cc1488a6506660d143608ae905660ddc120802b17ba0e641d48b45019d00c6002802d00b6002400680030072008c00985c515ba0d0c22f802915b200442e483a30b9e360468388d315ae06bc2f38c191c161a8c1318299037e029c0268e5b026219544778d571dd616b42ef80310b3208d4069823b044e06140e282730a5610143f2403184ae051c12c810b14162834503812d12b603cc148874706660d145748377048200ac5ee8e351c6e240c4828b470be2207a014c6770b5a2f9401885eb02c2030c56b8009000611bc2cc81611096173c02381870ab6127c04184b5098a12f42608a3b0bca212468b400d8012097c02d4009804600e4002802d001239c40148e09007a360456b804b15b206bc39788d30bce029c60c820f0f560c0c0198e5b001a0852019c05b00720014016803d1b02012c4698ad7035e029c01480090bce306410783031dd62b643978033038e00ec7048ae51ce23b7457189d300ca23040df801300b6214c0e0404b807a2b8c572804b17ca013c0168cf3056e03046c08c190bce0174028404f9dd600b40098023007200140048ae315ca012c01880330d2a00f46c080291c1233cc15b80c106ce14dc3e9803b1dba083c564827115d2013c0008ae315ca012c0b080c318a5013e72d89d3110a06aa025c67715c900f62e78ae48077152c571402995ca2b8c0138ad902c214ec014403380022b945718add004e2b640b080de805300a40dd84a08013125c00440218b7a000c0168ad715b21cbc67982b70182350c2f38d07065602cc45680211aad003e0018c83128234aa004cae5004600b401c805b000a000c0308e5b1b0200cc68388d300be029c00485e7183206f40b48ad915c60c0c24f81fb017e01cc07d845f15ae0a440038267001e214c14b8309009500ce57185c502c2127c0c3855b0b32172433d85ad017e19dc5dc89290d1200c41fb8405029a011c2f58c9e80132b5c031879f0b7a004c02d859915c6018c0b0884b1b022ddc1318007001233cc01d81eb10e6277434588990dde259a004cae300c601a4016805b00260014133800700c6172457185c51b02098c372872f007a003c429804f0a0202fc0568981155e20b42598cf3171a277431f868b006622144ab839f0ab6291c00481d515b901a668485bd0b3205844258d8116ee33cc01d801300b600b413180ad0966001c6c089dd0d16060c01981650dde260201dc02d08de078c166803b18dd018e0168d8115b2341c56b81af0dca1cbc0df8981004101865728001017e314a02fc1af15ad017656b8cf30dca21ca02dc001017e2b846298ae480432b5c6798020809f099c55b40438046004c002803917f203ec1a28ae9049e040a01acae50b9e16f40168cf3056e03046b38d5715ae2b94021855b1a8622b4195872f10b23224027803480872b5c57280170b7a000c0168ae50a76127c67982b70182359c56b872f068621644548d81191201e460c8035804628c456b803515c9005e0088043037200642e78016808716f4000802d000600140098023007233cc15b80c11ace00443518d5706b6117c7058043005a008c7058cf3056e03046b3872f10b2173c6c08c8918321eac01a4043990602fc2e4804311ba011447785cf189600bc6298d8107e2171468381f91cb623441488289026203541a28bdd00562b2457483248033004c0118cf31906010c0228a310022084c2e780190069012600985bd004600b4002800119e6320c02180451462355c1ad82b70182359c46e80bf0022084c34a86a30dca360400c8b8d003a0dd40944045805a33cc08c81bf0b9e360201ac02d000600140008cf30dca173c4398d81037e0adc06080a700221a8c22f80bf18961e7c00e83f11a0e234414880d50251007622f81530e5e305c5f3808302721e144b4861515610066009872f040e184200bc01310b2015c11c4011800a16f4000802d004600e456b872f0b9e006442c8c89002e355c1ad8d810022306446e8eeb004e3b6c57185ad0092396c5708e7108be02fc04f8c4b0f3e054c1e08d07035e06fc0de8169159206941c3818b04de04544b4803500aa188c5994019800a00b42de80171aae0d6c2e78d810022306446e8ad70e5e3bac0138edb0b5a0124738802f1a0e06bc02d8019003a096c1248c17155e26e4022405b8b9e2b5c01781af1a0e012400b8eeb004e2b8c76d8e7100ab00b42de800300460014009803915c2396c6ab835b1b02004460c88dd037e) (ReplayFast.packedGroup 5 0x214442d824b0025001600f8c83000e2b6456b800d004e005402980450032382c0118017005a015c6ab8eeb1a0e002c02c8407009a01843728cf3017e006c76d8c6f003a003c01080050fd50086129803904e200f401080631cb500861a280128033001c56c8017003e2b5c0068027002a014c775801b1db6173c02d80490011005e003801f190600b456c8ad7001a009c00a8053008a015c6ab8d0700160164203804d00c21b9467980bf00363b6c56e8e0900be00bc01a400d800e2b5c7758d070016016400f8c83080e0134016806115b21b9467980bf00363b6c00685ad1aae011402b8017005e012c00a8021024a092400c894f0025006601b805b0032002201bc03700120d7402d40379c1200d200bc00715ae2b642d6800d1dd6006c76d8add0022013c124805b002e002201acc6f0046003c19c80390086018c72d401f800e2b6400d8edb00763bac00f85ad006a001c56c8ad7003e16b46838cf3056e1b945568eeb007602fc00d8edb006e00fc028802100ba092473885cf00c60154004403595ba004402782490069007e0038ad915ae1cbc42c802700562c6400f803701a6315a00fcad7000e2b6442c802700562c641ac803b1dd6006c76d8add003e00d201dc00715b2099c01d85cf0fed00d602d80350011007600e800880a7014c00440158012004c00a805a80030004002812900b5018e0008c52807f016c1058012801b0034052402d800600fa005c02d0015018600288dc8047008c477405f8026016c353800880bb0024109801280b300b44694057804628c2028c00d0555013e00682a6809b00b42f3404b8372016a023cbe7001101060068a64807300e4564403d80722ba201bc7a7002500ce476800880631a8c02d402f8d2a004a015c155001100a61ee805a804f042c004402593f60022010c00d04ad007e2d68b32800f1e7c02d801f0966001c1338c94803f007c56e800100b600240e7805301be16b40c0401f95ae00bc0c380210b5e001c00f82d510b20832010c009001a004c02d802f0f4e006c105829d02aa034c12c401f8012016c009801b0372173c10587a700ae080c03382288037127c0108ce700262b5c0108025003e006c2e28ad90e5e02fc2d68601062a336c2778d1f0aba155c0c58adb090a027c0b18a8700b20b54289402195ae003400080030012008c2de802d000a016c01c8013006600ac34a80291a0e002c4698ad90dca33cc01082b71a86179c46e8eeb017e009c13182991aae00c4009800900b621643d380d30582173c02b4031990625042e78c53008a36041488e5b006e28c45fc834501f631bc19c8ae90d960ddc585832e804f)) (q (ReplayFast.packedGroup 2 0x22005c00b13fe0022005c025005204ec0428041190e183c0be805a8007260c0044001801a009c01580050ace001c56c8ad700020024422805a8003005c0088031003e320c016801500a6011402b85c91dd6341c0058059080e013403080bf00363b6c2e7809f090a0004001829080030cfc0b385c50002) (ReplayFast.packedGroup 1 0xae5017e001c56c801b15ae0034013802b002a005c22f8011000a20e40008617001100060008efb0066011c001800b13fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000440000000000800000000000000080000800880000000a01000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000440000000000800000000000000080000800880000000a01000a0000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000440000000000800000000000000080000800880000000a01000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 44, 53, 55, 87, 91, 103, 123, 187, 230, 234, 250] 0x4000440000000000800000000000000080000800880000000a01000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j1.mp hpred)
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
