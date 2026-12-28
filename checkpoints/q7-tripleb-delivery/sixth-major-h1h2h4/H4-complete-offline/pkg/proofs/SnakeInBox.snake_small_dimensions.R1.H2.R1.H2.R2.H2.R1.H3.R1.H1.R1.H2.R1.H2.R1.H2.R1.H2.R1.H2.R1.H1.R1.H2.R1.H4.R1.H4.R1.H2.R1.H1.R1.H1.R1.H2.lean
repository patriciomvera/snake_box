import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xc214426811) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x15a2744688b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xde1ac3184b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x72064)) (.fork (leaf 0x14227c4e891) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ce35c63847)) (.fork (leaf 0xfa1742681d) (leaf 0x12589a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1422644b889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1f636c4d85b)) (.fork (leaf 0xea1cc2a835) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xde1ac33863)) (.fork (leaf 0x1e22c456891) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xc21642a819) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1da394668ad)) (.fork (leaf 0x1a22c448889) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1bc3582f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c2344668c9)) (.fork (leaf 0xd619c31823) (leaf 0x128820))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ba2844e88d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x115623444))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ee39c6b8c7)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1aa1d42a853) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfa1b43584d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x14e29451883) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a2334658c5)) (.fork (leaf 0x1021842f859) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b62744d893) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ee1dc33837) (leaf 0x110619430))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1aa334628c3)) (.fork (leaf 0x1b616c2581b) (leaf 0x123816))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023c4688b1)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f63746d8d3)) (.fork (leaf 0xe618c29833) (leaf 0x105603262))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17a2b45582d) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b635469893)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x13224444809) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11a804)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1a61cc2d853) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee39c53867)) (.fork (leaf 0x19a2744680d) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12d82a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11620c05803)) (.fork (leaf 0x1c22844f891) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d234464889)) (.fork (leaf 0xfe17c2d84f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf21dc39867) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1da3345688d)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x202304588a1)) (.fork (leaf 0x102159) (leaf 0x122814))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1131ef)) (.fork (leaf 0x16a2744a893) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c23646b859)) (.fork (leaf 0x1021c436851) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xee19c1b827)) (.fork (leaf 0x1722a452889) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3a03c0688ce19832048050)) (.fork (leaf 0x1ca19431825) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x10f1fb)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ce394718c3)) (.fork (leaf 0x2022043f861) (leaf 0x118629450))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3cc728e3)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 41 [45, 57, 105] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1d239c54869)) (.fork (leaf 0x14224447889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x10216d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc611421803) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x19a3144684d)) (.fork (leaf 0xe61ac32863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021e43b859) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1722dc5a8b3)) (leaf 0x16a2cc52835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca33462845)) (.fork (leaf 0xba16c2681d) (leaf 0x124818))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f636c698cb)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x109147) (leaf 0xba15426845)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e635c69893)) (.fork (leaf 0x1ce19c23827) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x4e01c)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19623445883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe214427849) (leaf 0xb7d68236)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2ec5583b)) (.fork (leaf 0xe615429843) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19a2744888d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ea3646a855)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2402803004003004)) (.fork (leaf 0x1822844f899) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1a232462889)) (.fork (leaf 0x10915d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1722644a889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1d42a835) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023f44087d)) (.fork (leaf 0x10e1b1) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1141bf)) (.fork (leaf 0xf21642a819) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1da3345686d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xca15424845) (leaf 0x7a0d416825)) (.fork (leaf 0x1622a453889) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c234466851)) (.fork (leaf 0xe61ac31823) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023846c8a1)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ea3cc6a8d3)) (leaf 0x16e2cc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1aa1d42c855) (leaf 0xc658523e))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239c72869)) (.fork (leaf 0x11318f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ee3646b897)) (.fork (leaf 0xfa1b43284d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x19a32c6288d)) (.fork (leaf 0x1021842c851) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1b62744d81b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x106a0b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1da394568a5)) (.fork (leaf 0x1e62ec598a3) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ca334648c5)) (.fork (leaf 0xba16c2a84d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x16e2644b893) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f63746d85b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x106e06262))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1722dc1c837)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce19c31847) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x19226444809) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb5d64234)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xb215429815) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13e2444788b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1b435865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x12222408809)) (.fork (leaf 0x1422744c821) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b63346588b)) (.fork (leaf 0x1be17c2781f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17627c4e89b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xee1cc33837) (leaf 0x134838))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1e62d4598a3) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x19631c61883)) (.fork (leaf 0x1b617c2d853) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023c4778ed)) (.fork (leaf 0x1aa2744c895) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23646b859)) (.fork (leaf 0xea1cc31833) (leaf 0x103e00260))) (.fork (.fork (leaf 0x102145) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d22e454889) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023f47d8dd)) (.fork (leaf 0x14227c4b88f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e6394718a3)) (.fork (leaf 0x18622c41803) (leaf 0x1378be))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb1d5c2b6)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 42 [41, 44, 10] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 0 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x16224446889) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xe21bc3582f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe619431843) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1b62ec4d893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x102a03) (leaf 0x114621440))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1f63cc5d8b3)) (leaf 0x1ea2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae324638c3)) (.fork (leaf 0xba1542681d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1d439835) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd212423809) (leaf 0xde1ac2784b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ba354698c5)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x5b036)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe214427811) (leaf 0xb9d6c236)) (leaf 0x17e2f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2ec5589b)) (.fork (leaf 0xe616c2a853) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d239c638a7)) (.fork (leaf 0x19a2b44688b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b235462895)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2102202402803004)) (.fork (leaf 0x1c22844f89d) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1a232463889)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b22644b889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf21d42a835) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023c440871)) (.fork (leaf 0x1e22c456831) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xf21642a849) (leaf 0x121892))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1da3945686d)) (.fork (leaf 0x1a625449883) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1422741081d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233464851)) (.fork (leaf 0xe619c31823) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1b235c6a8d3)) (leaf 0x17e2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1aa1742c855) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1d239c728c9)) (.fork (leaf 0x10d18f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be3646b897)) (.fork (leaf 0xda1ac2682d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x13a2340e80d)) (.fork (leaf 0x15629c51883) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1a23346588d)) (.fork (leaf 0x1021842f821) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b62744d88b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1fa3746d89d)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1e62dc59893) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ca354628c3)) (.fork (leaf 0xc21742d855) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f63d4798b3)) (.fork (leaf 0x10e195) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1e61cc31833) (leaf 0x105e04406))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17a2c45682d) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e635469893)) (.fork (leaf 0x1ce1dc33863) (leaf 0x12a824))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x13e26c4b81f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ea394718a5)) (.fork (leaf 0x19224444809) (leaf 0x138840))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb4d62234)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1762ac4d83b)) (.fork (leaf 0x101153) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21b43584d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x14620c11803)) (.fork (leaf 0x1822844e899) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe17c2d81f) (leaf 0x12681c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e2744d893) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1dc39867) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762d459893) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19631461883)) (.fork (leaf 0x1b61742d81b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1161ef)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b235c64859)) (.fork (leaf 0xee1d439863) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1722c454889) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ca1b432825) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1141fb)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ce39471863)) (.fork (leaf 0x12622c41803) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xb0d5a2b2)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(bitC h 40 0 0 (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 0 2 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fa2f45689d)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x120810))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1d239454869)) (.fork (leaf 0x1a224447889) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x10c16d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xea1541a815)) (.fork (leaf 0x16a2b4548a5) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xd619431823) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17627c4d81b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021e42c839) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x17e2ec5b8b3)) (leaf 0x16a2cc4a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xc21742a81d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1f636c6989b)) (.fork (leaf 0xf21d439835) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa212423809) (leaf 0xde19c27847)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d21a432849) (leaf 0x12b826))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x5602c)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19623c45883) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc214427811) (leaf 0xb8d6a236)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f62ec598ab)) (.fork (leaf 0xe616c29843) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ce38c53867)) (.fork (leaf 0x19a2b44e88d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ea3544a855)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14227c4c821) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d232462889)) (.fork (leaf 0xc217c2d81f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722844c889) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1ea1d432855) (leaf 0x10d613266))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2023045f8b9)) (.fork (leaf 0x1b21642a819) (leaf 0xced96242))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x10d1ef)) (.fork (leaf 0x16a2644a893) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021c43786d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xea1941a825)) (.fork (leaf 0x1d22a453889) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e234466851)) (.fork (leaf 0xea19431845) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x2022043f879) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1f63cc6d8d3)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1822f45689d)) (.fork (leaf 0x1aa1d42e855) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f23a473869)) (.fork (leaf 0x11718f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ae34c63897)) (.fork (leaf 0x1da1b42682d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xde13c1780f)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x19a32c4684d)) (.fork (leaf 0xe619c32863) (leaf 0x12789e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b627c4d893) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba3546685d)) (.fork (leaf 0x10a177) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ee39c5b8a7)) (leaf 0x1ea2f45a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1ca354668c5)) (.fork (leaf 0xba16c2a81d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16e27c4c897) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be36c6585b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10760740c))) (.fork (.fork (leaf 0x104147) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b635c69853)) (.fork (leaf 0x1ce1dc33847) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea39452865)) (.fork (leaf 0x11e23445883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb6d66234)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1aa1742a853) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1b235c698c7)) (.fork (leaf 0xda1ac3282d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x15222414809)) (.fork (leaf 0x1c22844e891) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x10d1cb)) (.fork (leaf 0x10815f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13e2744d81b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfe1dc33837) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1762dc598a3) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1b616c2984b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023c4778b1)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f637c6e8db)) (.fork (leaf 0xee1cc31853) (leaf 0x131832))) (.fork (.fork (leaf 0x107145) (leaf 0x1622b41882d)) (.fork (leaf 0x1762b4558a3) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b6354698c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be2844f897) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e639c718c3)) (.fork (leaf 0x18624c41803) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb2d5e2ba)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16228448889) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xde1ac3382f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ca2b452825) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe61ac33863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1422744d895) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021f43685d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1da394668c5)) (leaf 0x1ea2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfa1742a81d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f636c6585b)) (.fork (leaf 0xea1cc32835) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb212422809) (leaf 0x20238440861)) (.fork (leaf 0x1822c456891) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1aa34c62895)) (.fork (leaf 0xda1ac3184b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x6704e)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15a2444688b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xbbd702de)) (leaf 0x17a2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2ec5983b)) (.fork (leaf 0xb615429843) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x19a2744688b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xd618c2582b) (leaf 0x12c828))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x79072)) (.fork (leaf 0x1822844f89d) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x19231c62889)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1722644b889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ea1d439835) (leaf 0x133836))) (.fork (.fork (leaf 0xd214424809) (leaf 0xee1cc33863)) (.fork (leaf 0x1622b448831) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1b21842c855) (leaf 0x121812))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1da3946686d)) (.fork (leaf 0x16625449883) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c23646b8d5)) (.fork (leaf 0xde1ac2782f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xca15422843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e2344668c9)) (.fork (leaf 0xe619c31843) (leaf 0x1288a0))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1422744681d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13683c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1ba36c668cb)) (leaf 0x1722dc598a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1aa15429815) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfa1b43582d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x10ca17) (leaf 0xba1340e80d)) (.fork (leaf 0x16629451883) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1da344668cb)) (.fork (leaf 0x1021842f851) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1762744d88b) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ba36c6685d)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ca334628c3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x123896))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee3d479873)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1e61cc31853) (leaf 0x105e04262))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xea1cc1a833)) (.fork (leaf 0x1622b45288d) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b635469853)) (.fork (leaf 0x1ce1bc33863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1be27c4d897) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ea394718c5)) (.fork (leaf 0x15224444809) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb4561234)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f62ec5983b)) (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ce31c53867)) (.fork (leaf 0x19a2b44680d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21b435865) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12620c09803)) (.fork (leaf 0x14227c48821) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d236464889)) (.fork (leaf 0xbe16c2781f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf21dc39837) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1762d4598a3) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1b61742d84b) (leaf 0x122894))) (.fork (.fork (leaf 0x720d419825) (leaf 0x114a27)) (.fork (leaf 0x1aa2744a893) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021c436831) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x620bc1682b)) (.fork (leaf 0x1d22a452889) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x10e1d1)) (.fork (leaf 0x1ca1d436865) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x110a1f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ce394718a3)) (.fork (leaf 0x2022043f841) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ee3cc738e3)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17a2d44e83d)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc8589310))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1d239464869)) (.fork (leaf 0x16224447889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1be35c63897)) (.fork (leaf 0x10616d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xd619431843) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021e43b839) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ea2d459895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ca35462845)) (.fork (leaf 0xc21742a84d) (leaf 0x124898))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f63cc718b3)) (.fork (leaf 0x16e27c4b893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b634c6585b)) (.fork (leaf 0xf21d439855) (leaf 0x10960b264))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xda19426845)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e635c69853)) (.fork (leaf 0x1d21a433865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x4f01e)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x15623c45883) (leaf 0x139842))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xb8569236)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xe615429813) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ce38c63867)) (.fork (leaf 0x19a2b44888d) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1aa3144a855)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x640a813024043084)) (.fork (leaf 0x1c22844f899) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b232462889)) (.fork (leaf 0xc217c2d84f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b22644a889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xea1942a835) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x118a2f)) (.fork (leaf 0x1b21e42c855) (leaf 0xce595242))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x13a2644a893) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235c6a859)) (.fork (leaf 0x108a0f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xca15426845) (leaf 0x15a29416825)) (.fork (leaf 0x1722a453889) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e234466891)) (.fork (leaf 0x1c61cc35863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x202384688a1)) (.fork (leaf 0x2022043f87d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1be36c6b8d3)) (leaf 0x17e2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1aa1742a845) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e23a473869)) (.fork (leaf 0x11518f) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1be35c698c7)) (.fork (leaf 0xda1942682d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1da3346588d)) (.fork (leaf 0xd619c32863) (leaf 0x12781e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17627c4d893) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba3546689d)) (.fork (leaf 0x108177) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ea3945a8a5)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ca354648c5)) (.fork (leaf 0xfa1742d855) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ae2644b893) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x107607262))) (.fork (.fork (leaf 0x101147) (leaf 0x17a2ec1e83b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce19c31827) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x85)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ea3b472865)) (.fork (leaf 0x1922a444809) (leaf 0x11e635270))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb6565234)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [29, 30, 93, 94] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1aa1642a853) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13e23c4580f) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xda1ac3284d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1322240c809)) (.fork (leaf 0x1822844e891) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e62d459893) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a632c61883)) (.fork (leaf 0x1b617c2d81b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023c4778d1)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61d439863) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x103145) (leaf 0xde1ac1782b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ae35469893)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17e2844f897) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e639471863)) (.fork (leaf 0x14624c41803) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb255d2b8)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 42 [41, 44, 106] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 0 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xca58d240))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1a224446889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xde1ac3384f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe619431823) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x104a07) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1ba354668c5)) (leaf 0x1722d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ba1742a84d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f636c6589b)) (.fork (leaf 0xea1cc32855) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa212422809) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622b454831) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x10a169) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x6604c)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13a2444688b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xba56d236)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xb615429813) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ee39c71867)) (.fork (leaf 0x15a2744888d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea3646a895)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x610a212422843084)) (.fork (leaf 0x14227c4e821) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b232463889)) (.fork (leaf 0x10815d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422644a889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1d432855) (leaf 0x10c611266))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023e440879)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1b21642a849) (leaf 0xcd593242))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16625c49883) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23646b8d5)) (.fork (leaf 0xde19c2782f) (leaf 0x130830))) (.fork (.fork (leaf 0xca13424845) (leaf 0x14227c1081f)) (.fork (leaf 0x15229c52889) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c234466891)) (.fork (leaf 0xe61ac31843) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x116a2b)) (.fork (leaf 0x1021fc2f83f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ba36c6a8d3)) (leaf 0x16e2cc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1aa1642a845) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d239c728a9)) (.fork (leaf 0x11018f) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1b235c63897)) (.fork (leaf 0x1da1b43584d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xda1341680d)) (.fork (leaf 0x1662ac51883) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ba334658c5)) (.fork (leaf 0x1021842e859) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1c23746a8cd)) (.fork (leaf 0x104177) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1e62dc59833) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1aa334648c5)) (.fork (leaf 0xc21742d84d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f63d479873)) (.fork (leaf 0x13e2644b893) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f63746d89b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x106605262))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xee1cc1b833)) (.fork (leaf 0x17a2b45282d) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b635c698c3)) (.fork (leaf 0xce18c23827) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e27c4d81f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ca38c628a5)) (.fork (leaf 0x15226444809) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb5563234)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f62ec5583b)) (.fork (leaf 0xb215429845) (leaf 0x11e88c))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x10f18d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21b43582d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x18620c21803)) (.fork (leaf 0x1c22844e899) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe17c2781f) (leaf 0x12689c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13e2744d88b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1dc39837) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a631461883)) (.fork (leaf 0xbe16c2981b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1181ef)) (.fork (leaf 0x16a2744c895) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23646b899)) (.fork (leaf 0xea1cc31853) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xda1ac1682b)) (.fork (leaf 0x1d22c454889) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ae354698c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x129822))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023f47d8f5)) (.fork (leaf 0x14227c4d897) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e6394718c3)) (.fork (leaf 0x14622c41803) (leaf 0x13783e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb155b2b4)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 0 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17a2b44e83d)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x120890))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14224446889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xe21bc3584f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1c61ac32863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ea2d459835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x10e1c5)) (.fork (leaf 0xc21742681d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f636c6985b)) (.fork (leaf 0xfa1d439855) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb212423809) (leaf 0xda1ac2684b)) (.fork (leaf 0x1822c4568a9) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1e636c69893)) (.fork (leaf 0x1d21a432829) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x5702e)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1962ac45883) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xb956b236)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1762cc5583b)) (.fork (leaf 0xe616c29813) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x15a2744680d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822844f891) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b234464889)) (.fork (leaf 0xc217c2781f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b22844c889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1ea1d432835) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16e2d459893) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x2023045f8b1)) (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xcf597242))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1101ef)) (.fork (leaf 0x1aa2644a893) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c23646b899)) (.fork (leaf 0x1021c437851) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622a452889) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1a233448851)) (.fork (leaf 0xca18c22825) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x10ea1b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e639c728e3)) (.fork (leaf 0x2022043f871) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1d239c728e3)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17a2d45689d)) (.fork (leaf 0x1aa1d42a845) (leaf 0xc758730c))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1d239c64869)) (.fork (leaf 0x12223c46889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ee35c69897)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7a0d40e815)) (.fork (leaf 0x16a2b4528a3) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba3346288d)) (.fork (leaf 0xce19431823) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17627c4d88b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x10c177) (leaf 0x1358ba))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x17a2ec568ab)) (leaf 0x17a2d459835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1aa33462845)) (.fork (leaf 0xfa1742d84d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f637c6d85b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1328b4))) (.fork (.fork (leaf 0x107147) (leaf 0x20230440841)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x87)) (.fork (leaf 0x17e27c4781f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ca31452865)) (.fork (leaf 0x13623445883) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc214427849) (leaf 0x11b806)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1aa15429845) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1b235c69897)) (.fork (leaf 0x1da1b435865) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x19222424809)) (.fork (leaf 0x14227448821) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x10f1cb)) (.fork (leaf 0x10aa13) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1762744d893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x110619268))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x14227c4e89b)) (.fork (leaf 0x1762dc59893) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ca324628c3)) (.fork (leaf 0x1b616c2981b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023c4748b1)) (.fork (leaf 0x1aa2744a815) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be3746d85b)) (.fork (leaf 0x1e61dc39863) (leaf 0x1318b2))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x720dc1a833)) (.fork (leaf 0x1762b45588b) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x17e2844f88f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1e639c718a3)) (.fork (leaf 0x18628c41803) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb355f2bc)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xc21642a849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1a228448889) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfe1bc3584f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xd619c31843) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1422744a88d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1021f42e83d) (leaf 0x11562326a))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1ea3946a8c5)) (leaf 0x1ea2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ba1742a81d) (leaf 0x12581a))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13225c4a889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1ea1d439865) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd212422809) (leaf 0xda1ac32863)) (.fork (leaf 0x1822c456831) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ea35469895)) (.fork (leaf 0xda1ac3182b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x6a054)) (.fork (leaf 0x14227c4e899) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1de3a4738c7)) (.fork (leaf 0x19a2444688b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc214426849) (leaf 0xbc5712e0)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24440d4891486cf101c201820086cb102c204820086c70f941f5821486bf3e647d442cd859a37fa1adc2cd1bf90d661668dfa86af0b346fc4355859a37da142c2851a1d0d4e1428d0c869f0a146854349850a34221a3c2851a0d0a5e14b8d0086770a5c67f4339852e33f219bc29719f50cd614b8cf885330a64671433385323382198c29919bd0cbe14c8cdc865b0a6466d432b8016334a194c2a718f50c9e1538c78864b0a9c63b4321854e31d218fc29318b10a6e14d8c48863b0a6c623429d853a30ea15dc29d18710a2e61582bb0516307218dc2bb18310c66575866286272bbc310431195de187a186caeb0c290c26574835483072ba40c14307869e21cc58043058716143a180c70f0e222c3a17bcb0110d228944fb42f390d2289444a408181020802172ce1311023852166cdf3000237d2165c7dd0fbe1f843f18219058f231c4658b0e8587082457b42c18132023a15acaf50ee22e343b7429f98a2314c053c65f014e2bfa14cccd7044a336214bccf519ee1d12146cce51696339a144cd111a260a1e0ea8af6850b340c1168d048507330c6608c95168a325a005c00b197a32aa005c2c1050e0a9c63e82a118de0a7c62f829b189e0a641428289051a0a5c141800b1f4e3e945ef400b80162fb2141c28317f50a5e14b8c04851b0a3460942898512308a142c28518650a6614c8c40850f0a9c150829305360a746488c93190231ec6358c6d18c6316c6248c3b056a0a2c1438c1b183a305c605812718110ad66158c2705690b0615382a10526329c6548c95192e0af46468c7b18da31646288b3318a50af664b8c9518fe2cfc64042bb8576301c10e8c0885770a1c60542b58dc22bca153cc71045231ca150c293053e3172149c2a1054e0a4c1458287185a30bc6138c1b183a305c605812518110a9e14e8c3c85430a6c625429f853e0a7414c8c3e853f0a6c626429d986a000c61b429b988608846224299850a0a4c618428585120a146104289851a0a24608428d852e0a346014297852e0a647d28fa317b90a660058bea852f0a0c5fc4293850a0a2c60f428585120a146074289851a0a24600428d851a0a4c7d18fa117b50a4e0058be8851b0a0c5fb428b850a0a1c606428585120a145ff428985120a2c7d08f9f17b10a2e0058be685130a0c5fa4287850a2ff414382891f3a3e6c5ea428980162f8a143c28317e10a1614282871f3e3e745eb428780162f92142cbf305072bb45f7400b95d22f82004c0091716002a140c0091712002a139c009170e002a135c009170a002a12ac00916fa002a003c00916de002a002c005163e001a116c005163a001a114c0051636001a001c0051632001a000c001162e000a112c001162a000a110c0011626000a10ec0011622000a10ccaef15d62c2a10acaed15d22c22103caeb15de2c1a100cae915da2c120fecae1001507ee56f800a83d32b6c00541e595b2002a0efcad70015076655f800a838f298400541bb94be002a0dcca5d001506de52d800a836b296400541b39392002a0d8c893000d06be4488006835b223c00341ab911a001a0d4c88b000d069e4448006834b221c00341a3910a001a0d0c883000d067e42d8002833b2164001419390ae000a0c8c855000506263ac8006830b1d5c003417b8eaa001a0b9c753000d05b63a8800682d71d3c00341698e9a001a0b3c74b000d05963a4800682c71d1c00341618e4e000a0afc72500050576390800282b31a4400341558d1e001a0a9c68d000d05463458006829f1a24003414d8d0e001a0a5c685000d05263418006828f1a0400341458c86000a0a1c641000d050631f8006827f18f4003413d8c76001a09dc639000d04e631b8006826f18d400341358c66001a099c631000d04c63178006825f17dc001412d8bea000a095c5f3000504a62f88002824f17bc00141258bda000a091c0070bd60012090c0070bd2001208fc0070bce001208ec0070bca001208dc0070bc60012087c0070bc20012086c0030bbe0002085c0030bba0002084c0030bb60002083c0030bb20002082c0030bae000207fc0030baa000207bc0090ba6002a079c0090ba2002a078c0090b9a002a077c0090b96002a076c5c7001103ae2e2800881d3170c00440db8b6a002206cc5b30011035e2d8800881ab154c00440d389520022067c4a500110336250800881970e1400240c987020012063c37f000903161be800481870dec00240c186ee001205fc375000902f61b9800481730cec00040b586720002058c337000102be19a8000815b0cc400040ab865e0002054c325001102560dc8004811b06dc002408b83660012044c1b10009021e0d58004810b06a4002408382da0002040c16b000101f60b4800080f705940004079819e001203bc0cb000901d6064800480e7031c0024071818a0012037c0c3000901b6060800480d702f40024067811a0002031c08b00010186040800080bb01f4002405b80f6001202ac077000900ce03a8004806301cc002402f80e20012016c033000100ae0168000805300ac000402780520002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xa2a2eec29f18ad176e2e78c668bb32bf457b8c2700d23092003cde5000e379a2ebce21000a388a2eace2f074638c22c1cee3137e3b82296c52d0b062c0479f8a431e7914b657d852d0b062c0479e8a451e7d14b657a8f3d0a5a3cfa2c1cf3d0a3e3cfa1edc3db1ed2160c7b343db96020f6c7b4857f1ecd0f6e1ed8b028ba73e241408f8a86533e440048f92864f0c7c64783290b9e0a84635431f864e174c14f831e8ba7173c634429f98a20a7c57880a518a51746148825f0142027457f899b15e10ac66cc82b11b35173e63084d118c517366608cc30e3e1c6410c420d8c021b2a104cafb1132268430188b4810f2bdc10480870419172e5818a910f222a0a2e3cafb116e22f430581a10431171632b87c08b871a5434b82068b7f2c044fb8bbf13f116f64878afe8b6f01e403a825c860b14ec182457f8afe16d62c18b008ad715ac58145b395ea072429281f08b631db457a45839526160c581414795e61bd40a385af8e020862119c231046608022d5ca8f139e2a122d4c82b05f22bd22d2c5150a422c322d0c6d115e1167e59a82608b3b2bd40e18af502f2085c0fa459b851e05e413145959602147425984d88b1b037407082008abf132426382008abb145c2918b0c8ab32bf41f089c515e5155e46288cf0431155657f886d132e237c547854e87470e8c57e455395fe24545df8916828f2bcc37a81470de115461b183c88a9f244457f454d93e62c021f7c93f07de24d22a4c291042914ce38d871d161d14c65138a231442289410c87150e2e2c3a294cf2314523c92289caff0432193c1b989168a07262c5d3898c89ff09745978260899714345bc850686d70dac28344af8f021df458744a38efe1e1458744538f3e1e74216c897040d101e47a840683272bec0c98407912e26121edcf671ed2114c54b8afe862f1fac3f38b0e80ab256c4aa82188057162c2194029969e083a012caf7005600940148055095d0a561ed8afc833f35346b1403d9b320a546cd403b8e061c14251403995e21b7437186d0806f24fc5cd89388053009c014803700720c5c015803b00aa00f40018025033e2bec57a8b03080e2bc4206818502c62bdc57e848d0a86141426584bd156e10b227cc4f915f513f625e853b0a0913ee48c8afe89f3064c44b898a885b220450c441b897a14f4282419f95e22bd45818afb13422bcc2448afb15ea2c0c20389c515ee19e41f88ab7126e2204246419395f6064c0cf88b4882b13cc580431780722bd401d8afb005200ac57b8317149214242a18afc862f10b401980390052009c0128037007a00ec001821d08362bcc4e28af515f62bc45588679062e20dc16a82d7047e21143ea87cf02ce1d0c20a84f8862f19e45588af709f6058c24a84130fa60c5c3d382d289f72bdc57e84fb062e11aa24ac49515e913ee33c8ab1138a2bc427d8ab115ea23bc20a842702ba1f3a27dc1a5127608640a889a1080113e655881a5127624d410c81590faa21fc213415d82be057220dc42d0f4200dc578803915ea209c01e8003043a2ac457989c50d3220fc33c84f70f9e1bdc37f8219034a106c20a44f795ea058c24a87d689eb1cc439444f38a0a2dfc28444f18a862bda135cf5104d63d4a217cb6505a90fbe0a583ee885b2bf457b8033005200942168b4f085d1076185841c89db3c8c7928a2f14620862206c8270819139e10c88671231139643489fa89b726f41c244d794fe2ee454244d18cf62bca267ce8b1d3d133677682551ddd12a67b984a889772dec2b644b9896215a2257cafd0a860f6a139c2731ef912a61398f7a894f288c5108b0e894b1a6c36644a395522a8c58744a185ae2d84169449995e2209c34c86cc892f2bec0d081a311650d461a88871160105ae57a876d02d61daa0c2c18515e90fc60a883f0892b05ec0b6876887e30fc410c416382c62bd2244c48915e1124e34a8648830b06140b98768891f1cdc10c448d95fa150c1ee4489934210942068400890f160411a856a87e32bec1f881ad116512162c0856a89072ab41c281a502a208621f8c15107e111ae57b85430705115e79184f31e49114e7b3858d1ed111164ab8b0e84e73ddc1398f78885310a4579416382c605943b444418f561ea4103443f86fa29ea20ac8f1082910be57b8543041d10b657b8543070510ae47483b9156206943ea8167043110a63788b9f0de5109e3d287a3040d10062008af0884b2bc441386990d95107e35086ca883b0924169441b8eba05760ae876a882b23bc103421384262bda209c7d9176e1f42206c837047a0b52203ca4114922c04258850688031b2c5cf86c887ff055410c43f9954a2aac58743f1835208621f7c1b104310f0e578882707850f8e4368a8f13e50da61b48afe87bf0f7c57e43d98f422c0a0c0c1810e7a2c021eac7a107710f4e43088b487872bc44d086a70d950e1e1c6838704010efe57b819b0a7a0b0a1b7c39706dd069649a81a512750ee655887ce87672a5453e43ab8e86081a1d4c7770efa0dca1ccc87f12690e1649e8bc112750e0e1068af687032c0c5418bcd14fd0dfe57880a305d2044a1bec9dd13be081a1bdcaad16050de63678af086ef26d44dd8b0e86e725141b94375881a103c100436986d224541b9c94904310dc63698af086df0e44100436d91ae236c103436b896e276c580436995fe) (ReplayFast.packedGroup 6 0x32c4196428b8dca0a2c64346e599063272194cf8106510d4e7bf832886773e047c243339efe3e1214dc29b1a850c6e14d8d4080170a6c0058d44853b0c6c694429b8dca0ccc1a9833b053a0a6c67846e5863634b2371c31b1a550ca67c1832884e73dd413943db9eca0f6a370cf6307b5188e7b086228dbf3d7c311426b9e7609aa36ecf3904d5173e79b85ce8b073cd42e7435b9e660d6a1accedf06b10d5e76e8356899b3b6c26685831dcd13362668ef28be339542ebc2e51c810d3e707834e869338341a443399c160ce22eace07066d0b9600385d50bae38141728e168baf175c71245d58baa38ca166cdd305990cbe6e7832e8643373419043559b920c72003c6db06aa001c6e385f11bb5001e0038de88db736c436ccd9d0daf361c369cd710c9f35842eccd4b068f34dc19ac2891a450cb666382ba8513174c1448347066a33a4662832c85130a2468a45d3995e14b66418c98853f305c14f435f982a0a7a194c35f0652174c7c7432986523e5a1afc35f0a5a174c7c6452d86523e52135c26b1e9e14b47a2426b84d63d622e7c5cf1e9a14b47a145cf84d63d5a1adc35b1e9614b47a0435b84d63d521acc3590b063baa1acc4cd1ded0d5e1ab85831dd10d5e2668ef4869f0d3c1ab82e51c3d0d5e2eb8e2c869f175471d434986920d3c1728e1c869f175c71543498baa38e219cc33906920b9470d43498bae38a219cc5d51c6d0cde19b833905ca386219cc5d71c4d0cde2ea8e34859b0b3419b85f11bc50cde0038df0865f0d6c19785f11bc10cbe0038dee86430d6419085f11bbd0c860038dec863b0d5c18e85f11bb90c760038dea86370c6c1a7829d19da0ce218dc2891a310aee15d8349066e0cbc67542bb8512345a14fc3210b9e0a7c18e82bb06361762307c60f009e2bc225bc4b713aa2c02324cf470a8a3d2224cced71daa126476a847b1dad12664ce8afe85db2714579420d85d20b9c176820d15e90206284850f03ba0202022c0410086011424c416f844a073c0ca816e8b570724195459f8442193c324459b851e05e42cf859a89eb089427a45338b562c0a298ca21144614cc29846cd8442124a179c00505e5170657886cd172a0dc216cc985174a2632140c2d516b20b620f9c46f050214842e041f195ea07c45a481f282bb057457a40d1845203422b6c56d1605159e2b38b028adf15bc58146d18ee62bd2219c43315fd1b3e000885c8d9727d458046c9800a2252363c2810b81044e0898af08d8b1b2c57846c18d922bc235ec6cd15e11a4e11486928d2b245c57f469192262bfa059c4d115da02ca19ec0010679095612a89cc8d1f22f457d468d91762bea26cc4d916011a2e112816e886310c457f4435886a2bfa21bc43715fd10ee21d8afe887310e457f4689845a1d6a047c221011d04460888af0822b045457843c7878e2bea01ac21d0069083e1078af6878b0f1457d44e189c22c0226ec4dd1601137e26f8b008417082c57b41f783ee2bd203fc00300fd07b60f68af483eb07d457a4687844a1ca21e7c3cf15f50f361e68afa87930f2457d468593ee2c02341c9f916011a063b78af48cff1da457a467d8ee22bd233dc8b315f519ae3b58af48cd327ec5804663916a2bea32fc8b915f50f861f08afc87af0f5c57e464b94fe2c0a004c00915cd191e53d8b028c8b27c45804643950a2c0a320ca81160518fe53e8b028ad315a4581463d8dee2bca31dc2210c9118e637d8af28c271bc457943318df22bca192c6f315e5014637a8af2809f01440278afb0c262bd214ec331064a332c666828315e632ac6588c9b053a18de63f86b719010c961928caa8c6b3acc02a8eb483df07bc57a463387360e84100449989322bd2318caf7039e0654161462f95e2183424c462d93062f0c4c443e387c62c02314c4b50401172600485c88bb317646144325864a32d21edc3db1ed9188e1ed8f6a853f0a7c62a45cf8b9e3192310c8b715f5187e12f8b4d04c5187673383ed1cd1186e6cc87e51b351856759894b1d6917fe6cc87e91b3517ee4de8af28bf3268420389851132081a2fbcafb078e030c1e445f587460e744c245f3800a08522f8cdd907ba375a2f7cda71b32366c5b443cb87962bea2f6c99d132e2bec1c583c68a8b151457e45eb95f617a61e78b230795179e26085e58a7a1782108c21115ed178e41f8af28bc314345bb85048bbf251c4a18b0e822f2bc408b8b23022517760e482e705b50ee633c83b88bb7150c0e1851087fb181445a43dd908a2bca195c2ef05a90c9e128824f04010c7e33c86f0857b072416a42a782fe13fa150c44712962bfa14cc3dd15f90a5e58084b10a3613620c0c21d0bf105fe0bf818115e90a4e3a087df0fa50a3647088dd040d0a1673383fd1cd103ee4c38bc71305002e14685db050a0a5c14d8cf305320c9c18f800b05260a841538cd319aa0af41958c8118fe330c6608c5118a603ec35e8af086573164636832b1902330c63186d715e50cae63d8c6918f2323c6518cab19710c7e18f8c8906560a0c64f432786560a0c1938ca31976002c66a45db85123472146cd311a5e176c68f828d1a41176e14d8cef06760d4c199c2891a350a6e19985db064a32ec14d83271949176e6688325196a32aa192c29b1942327c15e829d8516321214dc28b063e322a145c3250bb6177414d829d0bb2))) (q (q (ReplayFast.packedGroup 6 0x16657a803f0a3a05f40f7402580b2009401a49cb946a28cc10c49c980ca2bf24e3cb0115f621a434781af0c8927162368462937f218c2a649bb95e626d635686b1040d26ce0d681a3126d26c60d681a3127d0c9609a813f0649049e09381250c2526be31e81330c2526b657887010c1220cc4d4cb930d79213e336884e934f1c0c3828b0e906720cc57849a3972a13ea4cecaf30dfe19b431e4057804a015c01a496395f61a343478611126607ba366c6730d99252e578882f0c1a1002499ca430a3f147c58041a78c42069c331447b926626cc23d8afa926726c457f4931808600d2497caf30cf210a2495c2ef03920b5a494c1c90a3a141a04ac095042924964e7864a92472abc449489d913a1a3a48cc6790fb5245e1f98214910f0c2c44349159562244e33c8934916b028c45a49119a8e08ac6a4490f8e8a1f5a47bcd990fda366a47acd3506390aee33987ce85170a2c14182ba91e70d7c027829e91bb391c72d48d39a8e1dec6a441139e4628d47924031822600c408848cf9a8e087c6a448cb86e600dc1c2887d0cde0862464caf50e6a1dec33e48c5929219bc49d48bf9e163c6245ec7ef043122ee19983529173363445bcd6f1aed22d60be825a916736643f78d9a8a9f05f426f41678faa059c3e7415189f605442a748b1848a091c10048af847208ec10048ad9c020d4470143a79daa0e9c76b48ab9c020c1c70148a58ce224ec0ac87d4829724fc0a589348e571cac34347e3956219e41dc81670fa91f763ee87e2913b2e4434648958e72289c32248938fbe1e22448ccc31982055c0ad82148fc71f8c587488f9d563af2048c091011d223675e8ecc91170e743f348899c020d34701488783a60b4a442c53b0a1d070603281c0910704e40988324827719ac09d867c90f33c3c43bcf1b1e5121d633c8af290e7074c57b487185420852437c7210b0609cc36f833309520d4a433c73b0cfd21763f0821890b71f843494859862a2c3242bcd771b1921563c1867e90a718845dd865e90a314f43f443ff95e619e449d81a507fe18f2427c7e10fa9196e32d891a909b1f8433887d490972bc457d86090c421f2c0a08b930b412126328863a82e715340b98668908f18e45cd8050908b21b441cc663027a1a3a273caff06d20dcc32d84e69067182438085a090630724415c51d0995209657986ff0cde18f240ecb03047a20562c08568900b14742ed47f995fe21b4550854e8fef2bec3068a410cc51fd633a863a8fd72bc44d5860d15e2197441786c48fd3074c28247e783a616d62a185048b1f163c2da47cb828204f435e475795e21bfc32b837884e32c043a5875684df2c042928af50e76291434140e384de09c416140df81be038c100434d860e0d3457f47b3932a269425347b196021a0c3a581390f5f04fc33f47a795f6149402683c68f131d043eb47818c0606023bec1c504011dde5808b0f094e28e4342477386160b7a3b8c75f0eba081a3b7c60503011db60ba8197832e1a2a3b5c1750ed306f434541538d662bc441186ff0cae26841bc41498292054c31e44f58eba13d23adcaf10cb21bfc1bc47598d662bc44cd86590dfe209c1bc4757960219a434188690e7208620d5c683035615323aac9d113a6081a3a9c8630d9d1d4628d87468e9f19b43f0874d8fb22eb43ea474b944a289c10c459f8cce167a255c4b7095612f45808a910c7d029e0538af08e932bd410d804b03e100a657b8029070511fe1c980e308fd1d1e2838b5b0a1d18a62598628867b0d0419e41c1807e038c0e080348a572c0c2c082430ad5121e57f8581013610ca126c4871605092e126824b0401130e26284c3040107b657a852b02fa07b45a981ee8e7b07dc394c21704360852393caf505ea05d40f7436b939e0dac28d8b0088ff01040eb8034874f11fc4d68afe874b0e941d382008e4b275c4ec82068e471c8c4ce847b15fd1c8e4d18afa860f0c1c4378afa860b146c25583048dcb23141f68afa8a17146c1c5850a813f2bc40ab809f02251b6e7498ea88db33a4c75246d79cda3a0a003c0071cad1b4e7218e568bab390c72e435586aa1752332cd9f1b65193e6cf8db88c570d1c6c446279ae636222f8cd731b1d0cd619a8d6285130a2469f45d79a4a34fa19bc2891a710c766928d3885cb0b942f88e6e85cb001c2eb8e58800f0b9418e8337000e3822172c2e51c890c76313831d0db6372a313c5d90db236d22ecc5d30dae36822e9c3470da6362a1a3c3470c9e35d21a3c3350bb2359219ac32d068e353a196c289066a34ea160c22100260d941604289865a0a24693449b85da126a249c8f10ca208843cd8675092516ee4e3862a8b73294c52845a795a6293a2a5cad30c4d14b65678788893f2b3c3324323959e234a0c5c323031502ee24f80ba86bb152c1ae44518b76169a1edc5b908a10a2e14586e485770a2c65882bb0ba63322196c28b065a14b4659426b84d60f6a36ec6dd07b51b8613586e08e431b74370471f9e3e3cba38ecf211e591c6e78f8f2c8e333c0c78a47179e063c4a38aced106b11c467588ec28e1f3abc761470b9d623b02384ceaf1d811bee7458ea08df33a3474f46f79cc639e237ace651cf51bce1a78e4e859b36fc16646f19b820b32377cd971b551bb66ca8daa8dd7365c6d646e99ad635fa005c00b1ab51b9e0058d588dcb) (ReplayFast.packedGroup 6 0x74c3b94a3193562d6250bc525146124964928b028edb285c581426f8a3609ba0dec1bd0ed91d461c9875086ff2bc4236837e8583003416045e98bd22bea523c8eb148d065e260819690a7214c57d4aeb8f261cbc3ae86868aff15fc533856a8cc3029457586608633029418c4309860e0c224eac9d51a91175e2ec85d696d70f7441f82d696cb266c34d89888a6b2ab4321418b831614d25b1cab10c812d8625f84c104012d6e581855f0ad10b8e171855c96b319745a84b558c121a325a9ca8f16052d464368aa112352d3e4368afa96970e8c1b7898d13152d1e58188d9155a2492354caad0701039e4c5850305ae1aa40738af0968b3b341ab4b37966e2c025a1c8db0cea0e120e8c1d11683019401a4b3f85d60b845864b3b81f2080259cc0e502312cde3a587390d952cce39986869663289443e8a18965f08f4174825e965721b43fb4b13874e1c5a1fdcb1307f62c3258dcb1b0c2a2bfa034c06915ed01b6476836515fe26f44cd898880d701ac036825e822f2bc404e811696533ae4592ca2d1d921332591c38b131a17d2590cd4709463522383c70715e501e603a807904bd01c6038807704bd2c7e5788379171a168258ec79f0f3a081a58dceb3089a3ad258cc021003e224457889f115e52236446835687f7399c1fd8e68962f1d5442f86ce962b04dc10c4b139cd2399c1fb8afc87f70fec57e4b1191da260a52eca5d085b22642164b0b95ee074c55f4a499492320438a47f18d4219443c787f09613032410a407384b601cc1304b079b06186c6c68da293972bd430689ca960b16345784af98b16028c132487986a221e24c6c99715f515264c68ba113050a3e147854895df10142c0857095db03944f94ae9935e059c1ff4ae791ce23ac10347f191d619dc31d45ff9b32366c2ff87f1161d2b965808a9113dd2b8e3598ada8bdf36a42f78d831b192b8616d8b3d05a52b7e4e78add8e96287256dc8e9137a18b256ccaf1105e2b4a56bcaad0a6523de47b88b304312b4e57889a10c1a1af21e5c72313420f120fcc17503f10f2657d83cb16e20f22567c72313112b061a88f0e957f150c1614aab81461552554cb71086d2a8e32c8218952f150c28546b98d761ae41034197839e065a549c723132e10da543c17f0c890d365588a86860f0d341838afa951b2bfc21d8b3108692a1641f87ce95032a045804a8395fa2bdc02f8543052a017423540a796022a3c4e78a80814b02940534a818d962ea43344a7f8f422abc543455195f60e2c2a84a7d82ee096a2f4c0c5019217a253dc87f0d9d29a62a18afc94c305d452fc2f504b5297635389a11309296e57d84790f4d1d4e44b875294b311e41e349bf9602081c39289be94af081c1be887f14a7225c3674a518d662bca1e1caf10c1a0f0a527c9cf155a2a1a526c4370876026c1a0820094931adc57948398d1e20e40d68218948f1ab43fa4a43955e191a51ec0e5125516be37f85ae878f2bec1a5851b078d28ee579805117320cc251ac25b0116097a519cafb068a0f3a0c7c171031e1a2a518caf50a362c0439d8a450cd5268e5228a410a120e2c57d44b9960615ec25c406980d22bf2437caf10d3a0de221fcb03155e10fa295cb0310de1324295855e90df2c0c2c0856d0ade09041b2452b86ca14aa38ac28b19550f1657d83c516ee0f32371c58108651a46116821886bf2bfc4d18690853b0d7c69a8af715ea3484467829d1a7a3542324c64910dd1b7632486dc874f0e9c38a435b8c920d6a266c3a7099917661af86e286ab11ec1aa433988f60ce214fc35f053e17646dc434988f60d22379c47b0de50c6e1af831a945f0d7c14e4289853e0d7c144429b86be0a6a003c29f06be11ec003462b86be0a7c31545d386be0a7c2e942e5853e0d7c23d82e51d050cde14f835f066d1c8614f835f0bb236ca19ac35f053e0cd2196c35f053e0cb2145c35f053e0a2a1a3c35f053e0d1c6c746e980161ba238cc6490e4109ae324826a8dc3192437045cf8c92173a2c1c6490b05126624c87188e2f126438b4357874e0d5a1acc3a71da60d62516c4991dfd0d4624c8f00860f0c1c1a88afe83330664345403383de00cc0fa41cd839a07441004a2b83b607741004a17955e24965478924942b031410a4a0f95ea1b445d485b083db2bd402682f503d9280e2a181d70a092806020811093f736641578d9a93f32bec1f5804907990e561c78395040127de57f80a30b1610c24facb030f422ac432349f385d20a024f8ccc30e0e33024f7c9cf0e961a0a373c7250dce081a4f6c1d313d70c2c16d49e990d608624f3caf50c02272e417866a8c333c8c4e58f248bfb0a7c1af8d3506690fa61f383e91619060630c85fd0301279604e829104c5278e57b830b0336084245ac58b116927867298afd1cea39dc4edc61d1cb6275e71e8e4693ab351c467877f15e927363e88bb10f9d0aee41f879f057523ce3f0866d0fa506ee0dc81bb143922b607282e9050122ae41380a315e11b9e5808a8f10ca1532005c35f0dce22ac6998889139a002a455c31b001522264678d1e89333be425b8efa86bf33940bf8ce6853f126414f860f06bd126657a8499053e23cc578861106bd126657d835f00a60a7a23dc8ab15fe22244568afa874f3b5c76a847b09320e9c57d447b88f62bc24e6c29d053519ce35686730c75)) (q (ReplayFast.packedGroup 6 0x1a6c5a6c9bd13151be646a89bd16c918de5c78c450df117f65a686370bf9192662286488daf2e3c36b429f8c6e2d3414f46fb971e1bea267cb8f099d0a2631b8288800f18dc5a680068c5718dc5a6862a8ba718dc5a685d2866f18dc19b47218c6e2d3439043358c6e2d3419a432d8c6e0cb2145c6370515067e5a6819e868f2d3431b83468dd32d34374400b969a002c6b58d8084e7311413944a9988a12a262ecb8f1d0d316e5a68d6898b32d346b34b67971e3a223fcc9ab0ff115be581856f16ce15a242ec7df10b913660be857d09b11e9e57d84710f4d0b965a68b8f0c6e394c1724c57807a360a62acda51ade189a629cbe718a32a3c0518afe989f1ccc5b64c4d969a18dc19b819f11120cd2327c64f06410cfe57d821506c60cfc1e64c4b82ee2fa2624c86d182d311e0be8be8988b3dbc55c8f70971f39f44768e7e8bdf364c2f742af86f22e3c1b842ab855e0aac10a4b4d9aba08fc6af46e59606101425c44e19cce1b9473444dd89c22d3426e4c439e32300675c8c008097012c2a84c4195823c6a61fcb01144a19a23bec9a7105a2b4a14bcb0106960a5a0e5c1cb0ef91996369860f8cca0d52029c60f00a62bd261ec6a5134222644c34c3b86960f3a61cc6291456141a5dccb01144a2a023c0c38b07461e0457d454f896215f42a74237846e2ee4482493992722f2c49b4c378a4e142261ac4b10ea11b3e1038ae70d9d30ce57e854307160f5a618c17702dd30be57e8543073a0f5a616c3a30fce2bf2615c63715e632ac4f8832c8e2b1c5431bc63715e530a641b8e5e8b7b2bfc4d5865d0b79309e2bd84b109722d9c2b74a5391ce294a612c8ed0971153e580851d0a9d308e4098dae98431e4c3ca8206983f18cc28442a586c60a941f44c1d95f6180c44c89a10d19306e314850e983312c44184c1795fe265c27d4c158cf22502609c1c9182314942844c0f83a61dca454c8a711521b125e0ca1b17822872606c1cb038a0dd2605c7370b7d3026173823d057911be2d08379163e014c17c81ee88cf119c2374c078d4a1e02602c3211b4636da601c08d042930065928f0a97ab08bc16d4075886601d421d432197aa0c821aacbd506a90cbe5ea832e8de32f5437842cd97aa0b32003cbd5000d0b965ea82e497ff2a244d34bfd8d3626844c746918d2208525fdc47915fd2fe6314851b0a2115de0728af088a715dc363434d9132114a13dc8e9069909d613d827505852fde03482c297eb0b9c3b94bf395f6149c28e81a70c1a2bd25f8caf11356183436249e1873a21e62a184f28df3391c73089e10dea3a2437c8e9b0e123aac5898ebd0e362d1443c864893c339844f043b39606237c1d94bef96062b2c5f6c8e90c8d2fae34c8823103522de6d385ef0c3622da5f4c58b04b52f9e2c78a9104b52f96293851b0b7d2f8e29281c90a0d24164f68b3d110d15364828bcf0a991e0e6a387831a912f86293851b0c8915e62bc86c6920b241c48286448a9b241c482854c8a4f149c4998afa97bf26f441449179cce39a41428916910b22145ab84fc905326d41038899131502c60588af6903f207c4148b0e97bb1c8c4cb87a686d30da457f4bd98252283a49fc0050431045e03881168ce30dcc49f867107092a8e130825d05f20294362436995460da21afcaff128a0d7a058c0b101722f625edcafd06c6123253fcacb14fd2f663f38afc95c72b2c5714bd783aa10723cdc22d06c51e663cc879b040d2e3673385571cd10efe57b830b03a60efa3adcaf113d22e343ad4bd59b8a0be46e1429b853634d469e46a38d461e025e4cb010e7621b45e1c645177f2f3c2a6413f827e08625ddc58f151e10da386c70d0e2608625afc2310982066212cc0a305ea096c5af8258976319e45744ba987ba128441f4ba58cf226ba549c9970e462a4c062843297472c0c1b28814910b12f444246af96021b2c5de86828d571aac35782069743194c31d4b95926a2f1449b4b93842a0a3c0508b9180e201e403580d09717074c16f4a1194223c5a217c0e505de10bc16b4773845e1dca5c4c3dd06161f525c3c6151d712e16174858d05a9104e0b18495082511164a784449703028c12d435f90d60d7a49fc373043221f449f446f88de2c325bec2e901ca0b525bdcafb10c61fda5bcc6070d7927a657886590dfe1682053cb01151e1d2c4f780a70e6e27a259ac4bf09821ada131c261166a098a377c8df0ddd2dd6050821496e323a44de898296df36641558d9a96d32bfc21c8b35087524862c486c68ddf2a3c46646eb8dde1bac6cc8d9b1b222da46c1491d923a24844c14b6d96022a442a64b4b932e237c4c7414d8d7a05343624b3b85d22cde11e82de83b315340ec8684919b2c0c31f8bb70c851c5e56582d4899b2bcc6558637051512667338e690c3a233457d4141828204dc19843a79602129c5878a9b0d950d461d3835086b30d641a8433986b21c5a190c32106710c6e18d8d5485370a6c6ab435186a2126223dc3511e210d3e2668eb71d950d261a4847b069e3942516c3491c9920de1a48e4a899b133451643579d9e0d5a35bc0f516751a7634e8af285fb1adc57942f985f22bd417e883715e11ad635a8af28b531dc42d4881a874b0e945a54b1782362cda036c37500d921ee43d8b1694872c0c11f8a4293df27bc58046e78dce2c025acc2e901ca) (ReplayFast.packedGroup 6 0x12c458088df14fd34e60e98d389a9b35345794d51948a143a395c73f0e55353e2a18a031a8a14126a6cacb11be1acc59187e69a972bc435388270eb231ec3a54d45839e080223fc06508fd350e258850e97a719045e9863e975b368c1974a1f8fda24fc1554a1b943e2eb450d4cd1956e334267ec83719f935065808a2702da16fa3e0c11b0e721f0269fcaf10c121c0435e4d3b8cf21f5269cc58d16752f1617c86bc8b7b2f142de4d379cea1bea593cc9515e22bcc6558b2713e234c6307861b06a934be1aa862b0c36183a696c86d09b12d3e5a786629a57306457e4d29896220aa693c91704522e32692c57d047a15a25f1c36f17c5348e33c893a99772bf4729861d1975277e4578b848e4b1c94466432991ee000c5cd427384e60ca24eec9dd13be26ea68ec0e5171520e626484c71071346e327861a90731adc604415182a220e427d4d199d720d5a68bc6b70839345651b8a210cd12f561858bd482df05d40b74d13945a397a0f8c04703e1334e75d835688a7334c5c642ff85fe114a32dc9490cb52e765ce87d89a232ab455e848499bf196466f4a7f951e29fa687c5270a4a082248dc6591292246a5afc1c516bd338e67b86fb19c51a567298afd1c921a5472d8e3d0c3a32c2432c86514f51e9e57d83930f4d1f063c5885d0f81343639686869a17163c547856886a708742af433386660d4a684c6b70e41341e57989bd19d52c1e5838c988e1b330c3868cc09a0b180c1034d03902a2e0c2424d01970615a267fc28b063933f672f8cfb9cea316a67ccea30db11216202848493d706fc4f54111809a11c40884c878b02028c12f45918b22321a649cead0db6324a65cc1bf19c9310e71e869494ff273c53f4b979ade35dc2f88cb8956b3ab475e4009956a002234ac5d518ba394c36943559ade174c3078c5706a90a965cb869485470a9415183e893cb047c08783688d3f07844f246778d3e19da5b3cc431e4d21ee2c68af30df22bc2366c10b01fe1b32378c107021621ea1a4c6f106910b3616683488de71bc4379433b859a1bca139c27306750cce13983328df72d9c37d4cf796ce3a7262dcb671d350c6e18d8c5a85370a6c62d432f9b7a0cba62ccd5318b107be0f78af08adf15bc58147818d4a1e0263dcc7b15e1323e6478afe98c7318c5784c27984e2c0a67ac9bd15e515362a68b0097e7146c5f94b17823e2c5a377c6ef16052d661178b5891370e8c44d465591c219522bcc9d30af1317e3288c5e8ff31fe457f42af855e2bc2603c899180d153e2a78b0099e71e744e9874309e9060e0bf8182862701a4189431180d20c42649cebd1d72324a12cc58104b133463a18a849123330c6608cd111212a1633c8a8492332adc3a1891884ab14c412a84a697eb15f42b44721837e2fd21aac72106a933c672f8e7499df368c327488d9d5a2232676cea31d4d1b261b9874b0d920862190c17f04b50a7e14f83208adf15ec1b2856e8f1b1d0c3c687d297ab0b9c5ea4ceb95e619e455b899d0c7a26bc3a58bc1143e1d0443e85ae99d3166c2c08b9299cf273430987430256081a672c2e7047a0b6a349c66f0d2518e657985af0c72051a671c7091d562c4c75e8b451e2e2c04783852910ed33861b98a3099bf252434a4cdd833e17c2640c11f1901336e1b183cc99b321743e946c990fa21ac3644cd7941a281c4e6429d853a316262ece7318b9188e30d8da2872b0e54498426b9e16160c78c826b1e4e09cc3114caf99863304657889099ab1d3c44982188b871d0c2e14b9997320a4a669c22d122d3346002870c999f2b8416b80e1064d33362e6800699970be416a4cc988f63c6a2bcc78d0af1331e71f8afb15fa394c30e8c84827304e43624cc595ee34d446785d2997f16341954cbd81ca0caa65dce5b196132e662a803d1b4532de1168214996b36ec1974cb39e4628a47924b0980ba2c22519cd5118b119ce1f28a328cab19543394cb19ce23172657c22d0e190c06180874a9953090412182008f1f265c16c46738f1e19ca653c79f18d532963a08a270e721f7c3444b4984ba2d2412f48bb833e35e236bc19f0c4d188e45d835b0953188c25446658cca1b5a651ce491cb5156e2ad825a994339c462e8e9687e7399c1f98e68993f1d2c50d4c9d9736001447b4c559af2315264dc0050b9931566c18b071b1a315264ccdb706412c9e64a8af115e632ac4f8862a879f2bec1e78b270799324e19c835710ef1c6c56088770c9132463048620991f21b45478150991b3c8c5148f248af31d0c5994035808200d2240c2fb090215e2645c125040d001e00382e50dae322630e8e3c89b313645804c878aea15b2642c6d30dad320e3c6878f040d320608783730cde136a366c4270d9931fe00285ae948708f45214c7d82ee1a2a63dc6070e02170263ccb3f05bd137626e8b0098ef21f401b4c7586060b8416d46778f3e19da639c3dd15c131c634d8af2827304e41bc4ba1847e1e8417382d48cef19dc5d0455386e619642a947f98cba1fe2637c9ab10da198a636c22f13d900264e1800898d7194c3664c69960221ac61f4b5f82ea2d7a5cdcd990556366a31ccb9b0c71319e0ba868a902b2c0c202881498cb08a410c41ef963e168430881ee98c71a9430186c498c329a457b4c5f8f1e1b32622c679156e2e5236fc6df09512e3e4cd88d516cb)))) (q (q (q (ReplayFast.packedGroup 6 0x23644a040ab95e226ac30686c080132bcc0618b4b12d61be40558af10d66172458188df137a262457d80090a3617ac1f583e50bda010444e828f16c612cc3148233012e0ba430f4b639696030c4b5800915f6146c2a1850e969700244458b7f0a862d0e0e9850895af10b45fe4a7f8ca62fc252fc9b7094527fe0be8a5e928f05ac10c42d9932e10b416c45c9801212c43f3449191920e0a14ac4910b2e172205fc295017e0f5a156c3dd0559240e4de8b2a92032c044358bb883e716240f940099602002406188c482232bc417a811086db237c53f4115899e1c22004c7e7096e002457989bd160233cc2a1836d022a074c4d148fb8026005c56b400980122bca151c3e507d60a8a1d4cca91745002658080c30a862d2c46a86b3137a26244cc8947096e131c6408009044219d45a185911202240c4d18a81091e26bc510884111f500265a588d5128e12dc06180ab0d6626f44c48bdd01f626644de88d5160220fc6798679156e311426d83991202240c3b88a81144227fc00483a8928f251c0e985430bc12d2e44588d5137a12dc5808543022a074c4d14b2b935e0ffa56bc4c91a9d251e4a38afb01862bcc4b5c8d50d55251e44584b711aa2bec5808a4115e626f408a49438e6210b2155c2ab04bd23f6469878304312166410873b0cf9207e5808737144e16fa34ac30310b1030e5658b030d2a12c458085430186074c4d143a9870a0e644a389430bbe081c40f83a917b1030e5d38695096e2b2c58184b111aa23f44b580c285470aa415148fd95962c0c34a84b111aa12dc5d388fd12ba030a47ec8fd11aa140c4de8af281872bcc41f80c28dfb1bf40a84a9d91aa26f42ed469591fa2a7446a88ff137a2bca142ccb10d2a0fcc1428b9b0c1d2a762a187e8931b1dec344486593a2219247fc3a30716263428148fd91fa2b2c58148fd911612c4580897712de150c47e81d3134523f625884b715e6045247dcaf3135e136c41d85de908b211457d413f834e04fa47ccafb13562cac57d45c186e631dc10c436d95e2209c34c8c7b16020db430085c10dfe1d2c47d8a8111fa23e421248fb91fe23ec2124945954225124eccb1d150926c63a18aea891f2c043a5868318d2123a220c9e7040d02ae055844107460e741c58afb16062b2c46f899705b22bca1d9cb030f2e2b2c1d94945960229045e4494196061e5c54a8bd2813b0a3c04e8214921308c4618472596062a3c39249079602290439889d907c5231e58187a116c51106463844116e6150c0e9850891c7074c28848c7918e02ac4628b0091c3088c10a48c781562b2c58148c59606236456b444195f602ac2208af287fb2bec44c83fc88832c0c56586b3137a2d2c44c889708821f9c25b8aad17dd22765818ab10f422fbc46c89bd150a282448a480185da2ba23accbbf17c1037e06f847108c51aae4de86b30c59139e578865d07850a962738373054916460eb8d448a9b227457d42ad8e8a0b0a154c2ad05520852055c0ab15e5129e25e8590837b09040de449d91ea2224519449b9e62160a0c4c7d10fa62ed2076c5930b4902ae6a680ed15e2062424d88e301561a644138c7b093a02ac258839d081e353a24ec759133615f425883070a8626f45c783a3100a13cc6a7850f050e090c2938b730ada2bec55e860d0cf605ac4d88218893715f4258823d0ad111fe5808737144e1a120c4cb0101da2bc4183899b03120e8c1c587f6831303b42a1818886bb19e41b9887d156e2502184cafb085a1fda0c4c9bd11aa2bc44cd8b010d32209c63d83070cf2329c6a5838519e62adc1b983990e6e081c3008425120e153454084b71aa1055e39b85ae822b2adc5808cf30cf220fc1cc86ab018719e44d78ab71602231408a40bd817a030c14c409d813a2e42076c83f031212c40768afb11aa32044de8b01148212dc3598679156e26bc08ac74b18160ffa076c18909622c0425e84c901da02b406f84b7073a1acc183854308e211fc2af83750442090c04b808f08c6134417688d509b632044a3883f19e62adc18f8d5d0c7a26bc5ca839907fe35543a58207045a1cdc3a083af150216fc096836317822a744818a39131e055c0fd89a7022906060c082068313222c076416982d206243e843018cea24d2076c8d5094e0f7435983070a860c041c58801096e02b42588b01190226f455b86791aba136c5ca88811aaa30cc06183e701da126c4d7849d0e960d7454089090611200618084a707ba1acc4de86791aba0e2c6ab47758c1e331a180c30115f6265c3f383a3137a140a37ecafb178e2384146842d07f9129e46a84a68a271de44d344a79ab602b42648d38860326f464084b1160212dc359830715f6265c3168ac515921dd45a18675094e144c57d8a410e960c0430586fd026e19ea289c945160229041838a810d0a242439b8513135d129e4a18ac9158a2c0441d8801094e291c4838a808eeb2bec4cb8503112e18b45648b011482176c3b887310b7e0764510874b0c1619ec0a188c7103e1dd2180ca2114460c026aec0690c2530460e18c109ab71acc3f383a307162bec4cb89bd1315356612082430c65355e2a1850f075a19e42468881156e24d26aac8810531354e4408bda8c8b1cdc32245d18ba22f6a2edc997085a262a290c5250bb51206290848091eb175c47a8c58863f20fc18f4d4d9a9a) (ReplayFast.packedGroup 6 0x1c9e6248afe8acf151452544bb960612ec2b344d789ae2c0a366cb9d0fad0e7e25a890883830e7c0e046778fde287a29ac8db0ced14ce4388eb28a1f14d458144ed803a0064470401f8046007c4704379809a1c9a0f7c37905f207ba26fc8b1110d0d5e2c78a9118a2298204ac4df012a07d2031c06100c62d2212ec03b15ea0d0c57b41f38a0a2d5c28740839602273c5488270807703d407c803b0746157c57b87e715f900ee01d8af680fb0bac0f9403b86ae01f400080e515e6020c17e897d08be25cc22d845507461fa459a80ad00762c0c57888990d9a14ca01dc96516060e8c0e984f3160225cc4be8af1163e2bcc01d8b6915fe1fa425b896d15f613b4556896503a625cc4be8b031486097432384268a67109c21f44ed95e61c041ee8aaf12220ffc22687410f350d5e57b854315f9029e1ab8eb91d76185474886d880fb03d451584ed0d6e0e8c29983a301f203d403e858f145603945788af312ca020c17e8b1f0dfe1c044be8973139e1dd42af8b810a0e134c053858115fd1dd655686428a672c0c57b88fb15f913b65808bd315ed01f607a8a2b074601f459a85050a762bf203ec07d15ed00ee4e786ff0e022a3c2478a3f139e1bfc3808a8f0a66123c51c803a84bb2bc4094820d084a0b6a03ec0f501f2117c5dd823f16b62ab40728af115e603e407a845f177608fc5ad82fd010628ac5e98b0100fa116c4b68965163e1c0437f874b139e0e8c3e287c70f92184c56f8a1900d21514634407d85fa117c04180e501f203d457986b71776300c7ad8af112ca2c7c38086ff09da3c5c11f8b5b044a28ac52485d90536002c4f88cab192a3cc44be897308b60e8c6c186cd0f222edc3d0842d1ade36bc57d8e3f15fa394c6bd8bff06d6127430e86eb16023c1c45b833b0dde32d437b8aff1d2220dc2678e5f1cea30e403d807d15ee34d412e8c4d014231543138c991c8e32ec74b879b0e821f0c31a8d9b0eea29623cdc7010dfe1d2c57e8a19166222042d7879b07bd30e63f38af698070e8c2af8afd0fce2bda5ddc6b717760e8c57b88fb15f92eee5dd8af697ff146c61c4bbb960603d4515897d12e62eec5e98b0117a22ab43234bd393c22bf25ddcbd316052de66ad8afe957b273c29a4a71847e2af453885669507164420d4945928a2c0a489cab7122516de116863487c32a2c5ff42b78e961a12041cafd1afe1adc1f084b701ea2bdc0e68af301ca25f41d182fd01060894578897d12da25944b983a30ca22b5c4f08afb11f6150c5808b0318262de45a140838106278447d8b010ddd020e03e807b010612dc052825d95ee0e8c47d8b0313c22c042a1897d08be25cc22d84551806163c5dd8be7086609742db80c5056e2a0a601cb03155a190a541ca83180608425bcca9116f10f8657b888b15f90f7e57e83df165a0f826bfcaf708be11546bf8afd15ee0e8c3f3897d01f203d425b86290abe2c043774d7f9afe02944be8973015a10cc2c784b7098e2c0c55686429aff2bf41d187e696f3149c5808af10cae20bc137873b0f622de43a54d75945614126b9cbd3160500ae57f834b00550d0e57e81c30746150c28242cb9602162c5808343059535c625888049243148c4904d6d819212326b5c2f918d935a609083309acf0c1c21948719d6a2c6c4384d658e6e27ba6b1c8e106a93586268893686632bcc2d782190cde0cc26afc1c315e9025601980949ab70d042194d5780be0e0a0d1c1a10346197a6a8caf50e5e272a15ac9ad043108ae10a872904560ad2360c21b0d81353645785dc9a9714941e446a38d4601a45858afc9a8b20f431e4d39842200bc1614d2390461af41bc86090cae1d2a68dc7450585338e03a8b09087527d65818acb118f23a44638bd113e9165e548864a81db165c0764ca7839e13242f04c938a3612c43a34c818e762a443414c6991020f5a61dcafb0a3630ea62bc38b15f930ce0508b4898633ca478d8ac1168a33b475f4a45838614222accafd05da156459683de8a3f291428f4b818a4e141a51ac2e90b0208f45c04959847a160451a495192a225645874bdf820e03fc0828bde9817218c53d4bfd95e226844d64bf196061e44557838097c318547484bdd8c4632625ecc0a501460f0a5e4cebb16492f1e4d08afa977f142c5804399937a0e62025cafb0a4a006400d804a83e307c410a4b6d8e762db252bc8e914ad2ed63558af2949f2a444748a4e9183083c3a280290b2b20fc4e6429f95ee070c2a1829e813b0bd4147809d02f213fa165cb0102fa16520d7c1a3035e2862119c23311820b2a1c3c201070e2d060e68b4095532bfc5548434893b176457b8d351a7a127245bcd771b2622da5cacaf10cba266c1bc46238e2a176469e8a331af20d1c311819e97233c1c671491b9356246a5bfc5170a112dce29c85088b3f167c10c4b6387461a325a5c5d31a3527fe04b89fe94b3316c3858c92811f00341b2809b011d24464de8d2291c3351c6a48af7122223824a2c7a10c8d25065818aad17dd227611d89f28fbb08fc4f946c1845616c202ccaf505ea0162327ca5915f50a7e10d805f0051067e38a85d91a7a28cc18e819f172e35bc2e9829f18ae193a30fc2ed104917b65b788908bd7251458042338fba230c16540098012030c11988d51645172657d8a41169d08ce3598af28013172458180090186)) (q (ReplayFast.packedGroup 6 0x4a62a189a280a3014457880e101ba157c2804051896e00ac58082d10d6a208c0a984290a021324263858d15e626f40c980511012205c412812911ce1dc457b8af5036e150c57e41b78a12304c2938afb13422ff44c38bff0e960bcc39986850f7e22a2094c81715e6064c58086ab15f604a40af84f515ee2bd4609854315f904a640b8af3137a260c09786ab15f6202441288231602081c57e81910252150c57b41298a12304c2938af50e7611fc3428a250e9618e430381350cfd014628084c9098e2bcc0c9858d097a10a40a98823096e00ac58082d105921ad42558b330252202c5628ac900a22bcc4de880b104a2b245628823160225845738971036e29a457b41b78a121a8c2938afb1096180c3a582f30d7a18845e08a9b036e269a028cc6115e626f44128b010a12149c02886a315f626845ef4051840e21fc3a98afb1826285c57a86070e761d2c179867d0d0a2f0454d81b910be269c10c805100d21242094cb011666064c4de882317d620ec4208af702522b9c61e8afb0d46150c57e412990462c0456b898913062bec4ca89a50f662bf42a185091826285c1378af502522eac54d86230eed1a8e2848c13142e180457a46238322081a280c4b7128112ae35a8af3137a1d142558069063d12ae1648b0b15f910a625b80f901ea157c4a042f38a4e09bc1388afa836b211c57941af8cea21220a9c153097a2c0c56588e90955054e280802d096e00ac16882cf05921ad415f8af91282157c11080dd00ce054c57d838b15f9054e57989bd12820e8c4118b011342054c5fe8b65130e1d2c473881710162b145648cf905e601a46818ae70d46180c6318af707061d1435e8afd043e2f041c581af0afe2eac55c87b916621a242d741af84e21abc0da8bbd02fe1ce44d3862304322a9c0d742f395e626f45808c0700a210a4573891f125a2ccc399873f0d5e18e454d82f31186269a681cd1b16652be61ce8afc80572be401584b116050f1e1f283eb172500ae35a83c701ba019c07a806115e22bcc56588e9137a2b8c37c898915f61c8c01543c795f20f1c07c86289903233c0cf43c795e623a45658af90d6a26f45b886ab13120e8c39184b3096a18a43ba8027078e2bfa212c60d084902d605a802d04012be657c8afb19020e2c57e4af999022be41ce8afc87a726ac1e94d018cae0aba67ccaf50ee2337e520873b13952be6640802d07460b4416782c90d6a0afc5798ae3137a2c0c57c8ae318492be65788cdf1026202c0738aff097612e455c88ed06ca2ec425d81770d1609a457c40e7932e23540734cdf962203ec25c8afe984b2e3c4d08aff184a2d9264dcb1911a6326c470494790fe2862478c8f10fe91cbe28d85430a2116c657b821b1aad0f0e57a875d1aa1064e3288a46827f2bec4d08af50c1a208456983c3029a194409f88970326069c4258817128d04fe57d89a115ea18344108a1f0ee21cd439785b1085a04fa640caf70fce2bf24a4c60d0cd51a4e37f89490d2531fe55c8ab10ad91706090811d02462adc2e047898fda1e22237cc7f042907be23781ef15f50256039809498e71d045954c69860e0d2c334479f8cea20fc55b879f02cd313669a8af715e232544f88c4c98cb0a1c2824c55977a1882624c73b143d30e61c58afc98630e2c43c43cd868a0f325d7cbaf0cfd300e74b845319612ffe4da8a71885a261a490c47d12410de61bc8af48fb31f6453887d0973f074c4f0476f915e2df2055caf10fd620bc32e8b9f0155172630285c88eb3146c6a1451f8a3e1d6229fc0ff085a1dba187c3a307161dbc57d4295861e14fc14a4bf58b2a31cc4e64bdd8c661f9a5e9c6330a092cb607080411129084e57b8211165a084a1ccc679156e0e625ddcaf30cf226f441f86b30c7922b64698c6511c11b1e11e88ac8a1f23a428742f185e21b1a540c635000614ca522c6691502149c5228af4976f149c2654bb395722ac425d4b9d95ce1fba5b6c21910ba1fb411e8c8692b3028c4ac4b5d96060c9c25c4a5994822962346cbbd0d19150629c854116192d5e3598af286eb13241ba4b4b95f6265c5a74acf873a22122bbc42715622ba21bfc57706fd1486004852115e91c462348ace8c933a5c756871116261c6c618864896831c0459bcd6504312b7e57983dd0cf2184a2b2c23f0ac92aee27582c294b32db4580450f955a143c5d9864694971d145854a49964a28fe67c8eba916322c448245658aca191a3b7c75f0edd0b7617e881105b91c1e5818d010ad5177e2ef89511551040e64b81031929034638380d0943f2bd43b8866a94070b9c59b49e58742280a4b2c53d097a14324b1c3071a59242660888ff80122bd2260c4c10a0922d61b882af00a7014c57d466785ea22d2326c64d0cce18ea468cbf516051c36090811f0e1a2bca18dc31b1a8e0a6c5178d211a3e2d746a443ed95fa2bec1f688d08b472aec2d1452f95f624cc297430d95e2013c18646fd8dfa2bfa46dcb4b033d0a961528afe8c4715344b14335866a188a44ac011168121ee19a8bdc850b0a1457e47c182461f02438c8271ad5090e6408b00811f090c04747ef93a2302a3e4c39d11fd129e2538b02863f0c7c57945218716148217fc47d05fd12162428b028f8f340c58147c59a2a2c02118c895160105be118816e8f87337c57f479b824227923bac6b710f5) (ReplayFast.packedGroup 6 0x273c4a0479d814a2aaa252caf10b5e12923bacbc316011dae11f87a105b51cfe4d0894a8d6b36446d34417882e2bea349cb030492054a343ccf315e919f62af87e68ceb1e0c45646538abe222a31bcb350371188e10487548ba3197436a45cb957233522cdcd3515ee2bd46908c80859316bc1644499955e172a248c58f18a210ca1f2c4e315750f561c58c128633150c1c58c10861f12dc3a284eb14310b3e58089cf10d20bdc61f817f17cd0aee55c874504fa0aea108c061042107d60f0868a82ab2bcc337863d02aa24da046c653085900b646a802d15fd022e045808d03e90b264118d0080972bec2cd8525009619cc10a402d91d223b440e402b805a2bfc46a802b0d6a2bcc41f8679137a26bc1b984da84d31d1413e8a848187030c57b40e792922bd2016c269059e00b45d980e705921ad4579883f0cf22a1457e8a4b137a3572134c2cf005a2ecc01586b504d223a4180caf3107e19e448141b98a7606e2168c39d09f90afe33c89bd03490ade4de891284d30b3c01684bb04fa0b2435a8af3137a0c7c0348b0b15f906e61ce850481f709b464340e781ce03ec57f416d82fe05d433540fb95fa2354409802d0d6a2c8c3f38af681cf1e84409802d059e1ad440e881511da2bf40738983137a2bca073c3a30fce2bda015c02b15f9019e41f867902cd00ae57980e715e2019c016802b16020b4416782bf107e19e413480fb059e0b44016806701ce2bc435a82b681f72adc3a0816707aa03ec3e88595101e1fec10e816d0fda05ec26581b909e2149c57d85050cfa180c1d183010f522bfa180cb03174616040ba8260856f19e441f81b90a762bec28283a3073a2e3c57f89a117660f9409d42698f3a3342073c2bf0d6a0b24016806701ca2bcc4de831f0cf220fc091811f02362bdc3f381e707460f5455b8b0302ce204c07340fb944e1e7c55b8755128e081a073c0fb16222bfc5b687d88187151c1614067805a00ac16882cf05921ad415f806715e2039406e8afd04d22bcc4de85050bc22f4c1d18afb01ce2b8c57f82b715e62b8c4de83a301ce2bfc06188ed1039030e4058b0107461fbc11280c315e626f433a861300d218c2061c20715ee06545fb830f01862bd215bcb11103909a657e854315ed087e57a860d0cfd06ee475830082a72c0c2cc84ba818706543b5406795fa00b416881b915f62bf401686b500ce02d40a9406780ce2bf401680c31342054c1d18af316ca23b440e41b98bc2150c57b416f8e7e34320a9c7e715ed030e4458af6816b268456588e90be9019e57f8afd005a0b4405a80f500ce2bca05acafd15ee2f74004816f15e9019e5c783a309e21412016c02d156d018610f877b15e900b657989bd0d6a00b418f4051840e10b45ce402d95e620fc57e82c903ce1ad45798693098e13244de858d15e220940158b01096e12f459887fd0d6a0b24168802b160212dc57b8693097a131c26486b70b1a2bc40a98af3137a014416782bf045a289c50e8a1903722204016821d025a157c5c7806700c22bfc2c085d104be2b2c134856a805b1a4c25e84b700562c045138a1905920b4457b8a1d0372131c264858d19562bcc626802d0d26131c264858d15e212f443f86b505920b440158b01096e1adc0a988130eea2bfc13e87a110062c72016c0511ade1ba414585d9053635ec3758c9515e227c424e88b7172e0cbc1a4854300d234d408d86b71d8a14a478b8f311e0e0c4406185bb14aa189424f80511ade1ba4655828b0bb20a6c6bd86eb0d26131c264858d192a2bcc57889f1093a22dc6268b97065e0d241688af70a860b241c18d35097a12dc0158b01144e286450e822d1ca61ad435b81531d8a3cc416782bf0b020adc5658ac91eba159c751849903761bdc6a4802d0a1235541e3805d1c7a14cc5c988370042188c5c88cb11cb6391c05a819e856f1a4c26384c90b1a2bc435b86b5056e0e8c1c58bc702750ade34984c9098e1dd40288581045a2bdc2a186b505920b440158b01096e12f435b858d15e2054c57982cf057e14246aa8527078e2bec24889a102121cb409d8319056e1a1a061caff1d1e1be45c7861501862b2c1d18af51a423d7448488cf033e38f45168ea30c6d1ff62d78bba83cf01a43a28b0a816b347c0f38d20805b00b405a852b00c209a412f42b78ffa0ada2e8c069187a04b457d813b07161742401c21d0a55054e57989bd107e19e45dd8ab7063e267467589af0a8a06e43a58745150a1f4415d8b3114322bf4409880f0ff61e740a985af10fe2bec0bd82070716049c6098a0e8d272c0c565802b16022c0c46346598cb21a4a3d4cc6f15f50f964098166856f2c0415788a90e021bfc15b43cd87ca0f323bbcaff014616045bc46a395fa394c48b86f68c472bf4729891719e1105e7598b1b0c6a105c1168cda89572c0c3d4894089231ad44de8ae30d562c0c47584c70992054c582442995e61c144dc863c837301a42a282c2836f19a45d586848277261c5e5898480a304ec028879716061e543c9881305a21ad426484c70d6e16345798af1137a054c57d852515ee2bf41c585430a11054e4d08a70827701443cb8b030ff6203c4018813096e00ac16886b50992131c35b858d15e62bc44de882515ee26f45808af50e761e4c0a98c2115ce260c57e819102521a1409d874a82a72bd439d89e715fa))) (q (q (ReplayFast.packedGroup 6 0x77401247e193422d923efccb5185100be57b81d313c600bc1df457b8faa0ab40c4454d95961f7c3f08219034a26cc4b088d512e215ec57f8b030fc21f7c10c8af5035206c42a6838b052e2bdc6498685096e1f9a2bdc87d126d0a5e0bf873b160215ec14b461195ea290407340538c22014a2ebc5d718b234d40cd4b5f8b1e2a442b54b33960221a45dc4a1599ba30145008a0d807a319a505c43700622852503caf3195627c419b49d1946622241454993936e264c4c749518dae2224313485992a2095235cc1bf17a917262e48afa89df10b45f5419995e6066433c41c595ea2904624419998d612dc42c8af503e62bf442c8af5139e12dc0cc8b0307420e6c19384bb09de2c0c0e28bc28333273c4e889d315fa066442c8af50d720e2c57d84b71606072426583a107360c9c5058a0715fe21b45798a0d1a1e2bdc57881bd197d28360dd87548d732c0c1d0838b15f60e741d18a0d140e12dc35c8a8716660e2c57d8997073a0e8c09d4b3395fe178c5f58cd715e229845e14a879016204c3e7485995fa12dc42c83a30716273c5058a07096e2a1c40e88ed17562bca543cafb1482282c5038aff169618143aa81bb15e521664288af68bf717ec6ae4645835206b432f459980560b7a2b6c85915e912b665a88c6833306645998afd13a6274425b8b5f11aa2c8c4da8af283332ccc4e78b030b322bf45e784b70d2609242b6858f033212dc32289cf1606166412488d515fa1f244ae84ad150d19164288af683332d7c1d1839b07162bec43689970c8a2bd460c81c903322edc0098221197e1d541048af08c8b273c25b856d0b1e274c5e784ad0c892d7e4288af6950f2bf41c58afb073a0e8c4e78b030b3212dc2b6858f097627444e986b9179e191457a8a8704422d7c3194a87953a2bca0ccc39b0c66072c0cc8bb7150d2cce4e784b70d262bfa37ec599046a2cca322cafb15fe21b452086450df931263028c4898d714ec57e4c679b061b5a62dcafb0c1a26843104c1585ee23f2145c28b18b234d467f45bd8b7a2bfa5c8c71511762e4468f45bd90da2a842de87f88dd31ba460a42cd8bfa25243758c4d05990a266038288965b39dc62d4a2d9cee33da37dce770df51bd651686f4957b28b47304837906e1bd2555c8371cc10cbe6d2832e9403369464c431b863635ea4c2c31b1af9002e18d800a85370a6c6bd4949853635f22fec29b001517c62fe85f08c4f17f431347158bfa35e22ebc7150bad176638a85d885170a2c2eb413f827e2bc228fc51f1601236e4a48b02908f0bb4500472f908e2c0a24cc38b0e5d0cd619a88da839f157c24c4171839e05c2420c84115ed07160e2898494b32af4581479f8f3e2c0a256c4ad16050f4e1e98afa89232a3c24846738ce62bea4a3ca591601248617d892085bb08fc16e438d871a2cb229fc1050a7d143e2878b0291cb239455548d7928e2bc20b7c9d302dd06ee4de81ba8acb12dc2b2486591ae21921dec3bd0865318657386aa98bb225c47387ee989f074c1b54c4995ea20846244c3f939e2fc260ac6eb18290b3665a82cc982b21241664c078516176247acc3f0056301c517829b19560a2c47a8c151afa1bcc45b8d6f05d231346078af6989b360c30d86b48cb31f8432c4c3f980e28bc14d8daf0676305447a828b195530560058d7d0dd5126658184b70c5212645804c0795fa347c18c8af697ff0c6c6b7800b1af61baa340c68115e915be4f2856e97f700246af45d38ba634c25f5c9a10d4e04ea047c013011d2fa63598af2900b201447f4a61814616041208a6097971d0c3e74a8196de2a024ffc015001a32a44ff4bc7814629825c3c6db170d2f0e581836510390636183886d0f4d05c60b8818d09921a2a5d7c9bd0a05240e4818b02975719e44de8934947f3a4436d8a3e81072c0454889cf010608645de8b16973b12dc2f04b9795e218340a64b938f1620fc3a74b91919e2bda0a8c17302a12dfe0518be896db2b2c6364b338b0212f42b846d398ba394c36944cd899a2bfa582c60f15f313b43c18c9c957f2fec5bc45b583a616d255dc00915ed04461008043070d025e578809702212aae3d28c6a94e32adc60a4a018cf224da340cbaf0d0121e60e188788f8b2c0454787c48a230e4c28849a995e2028c23c82e91401261e1c581d30e5d26162648c6692c718a441549499562109c323494793521682496ca41103d247e57a810701fe29043028a1e90cf149c28d852516022bd4417886691872c0c11a84bd02a5138e27188c2920712f40a942618a3a0982463ce5315fa1bd437b8c89106d230e27483d68eef14dc5bf44cd88f21dda24ec4cd093922b611d8239112b16341008633007e22522fbcab11a7511c657d804d0a4a11c41c985f6915320bc4138d6f1b5e212645b8cb4908f23544768aff0b0215aa420c1c3157d0986258896281172bd40bc808b04c1108e0bf82f682af2bc457a80e702ae18ba210c4230842096a41dcc4f160116de43f86ce898b16dc299448795fe102c24341bd898a06f2256c57d095a15b237ac6f51ca6397a129caf505ea2e6c0238252863b150c5e9419b8e2a0c72061c19b01851f06411865d15421f02134cab904d1200e6688ae68ffb2c044348a25036d1cf62988d2284a72bd46cc89fb04a61cf23eccd3d146506de0db8b008f532c0c202856a8f3f) (ReplayFast.packedGroup 6 0xf145f98218849702d40e985e4832b2bfc0ca8afd15f60c1405a4195832a1e5412540b58d4e02d206fc0df11fd02d605a8afc81c70c2c177802b04920b7a06fcd29105612dc1d940b581c6002457a8bfb01be174443c8d29016a2c0a1f7c0690e8a083a1e1c287038618421b5cb0104e21ff42e58b5e86bf1b4c74b41939a7a2742071c0e30f2a064c57942c9956e224a099c1210591038e3c58d2d01be074c0718afd0a860e744f08c370a0a12dc3fe835f01be04cc0e98afd0a86038c1ce85090a0a12dc14b8cf90f3e01a401481e306ed0d7e55b884d112608646374297912e239c60541339602038c57e81d313c1038e071879503262bca071cd2d01be1e2c0e98ab7052e2c044d08afd06be04cc06f82971602074c57e835f06d6095407183a115fe01a41e1852a81c7037c58081d306be0dac2a180690a12038c01481e3064504ce426889302660e8c1f68bbd176e0fbc25b8ab7043221f45988a530e86081c3a981ad15e619e449c43ef826e2d521f6cb0113420f1410c88690c461ff21e2c137192104ce55b878b1a5a224c42680df1602208c0e98afd06be0dac2a189a10d4e336c61b84b70ffa086409981370c121b54310842d0e861eec36643c384ee09f4420436b95ea04a41b5437784920c8a1b5c9a115ea33e41e1886306110d7e2a183190bc233e425b810d020e218c44b85b6852f037c57f8d2d052e2bf40e98c30852f06543c58ab703a633dc426889315fa26842a184cb105613cc4998af50746316c5f98b14832b2bf4125823f0f2e1e4c25c8b0309de102c20484b1101a1644265882b0ade24cc0ca868b02fe272a125cafd0a861a9c0e98cf709e627941d180b507362c0c1258c2515e5075638a88891175064642e8a3081bf037c0ea8b0303222bec61a835f1601037e57d80df06322bf206fcafb0322075458180df15ea34b461a8b01052e208c0e98afd0a8604a42f08d23096e0dda06fc19103aa2bf457a8b0315f634b461a8b0119e60a5c41181d3072611a420286a700d2150c68d8cd7025214242f08d23096e131c01480df06d61fc422040df95e6195c4ce861f0dfe257c23180df10dd0dae5808afb0e9609bc342858f060e217c03a8219045a01841b1886700a60f120eac6a703222bec69688230f2e2b2c40d81d507da143c1c9836a87db064457d8255186a2c020c8c19115f6074c57e854316061e5c3cf8501177d06460c88afd076b2bec2a1838b12110e9e677864886470c2c01582de84ab1e5c5658a4e8447186c5d6419d95662a9a0c8cafb15fa0e2c2a18aff1a5a208c0e984990fd20f5461b84b715ea0a5c691837715fa2bec2a183d515ea0e2c3f484b70616079c575882303a630dc57f82971a46131c2848ca709322c0401580690052064440b8ac9158a15b450b89e70f0a1dfc0298311070e18942dd822106462954103856710fe09520c8c30b15fa01a42a181d300522bec1ea8af507161fa425b81e715d609244118c3715fe0a5c69184c70a12329c24c802b0d4e34b4111812b101e2b9c188854b113e0674205838700a60ed44338d5519ea1e143bf80611622262444d89a5132a06441d383ef0d09067601581d306160b7c57d8b010d4e2bcc4de81930a9216a40c8819d0a3e11fc3428d3116bd088e57e8543061601a40e9802915ea079c575882315f60a5c691849916021a9c696881b0ada279c3bf8c2115ce0c44312852d15e626f42a48711032219cc111437795ea26c43c58b01156e1fc4449884d088208643a5885f036d09565e08c9f144a288c3d9844507da0ddc12a43ef95660fba3c3c39d1ae119ce57d838b0ce60f340298a168447088c51081b68447088c39d847f036e1e1c3a582290455088e11682230f0d31561ce8cda962f3a4467d4a318b8a08623e0ccb114591d4e4d0812518aa30722e8c9a10d4e2c042e8886d15422354518823186e62c5c3a98230871f24cc2654369836e163c6b3433d871e0cf21afc6a715fe2a8446a899b0f820d7c2e883689aa3344c4ed4d4b91a61732624ce471891350e45d8c9b0e2934ee45d8cdc9a632ae41f74d2d95e620fa220caf50ee21102553caa7094519266148cfb1c8e133c3244d23826a04c433f4d1b8a862422624cabd1891192672d8cb11d221922308c61115e933f630e8cfc8bcb12f42f246118e7618422e8c1330262174268aca4118b51d4e25b8bb689531fc43a9435b89523cc41ad4a4583e612dc52244f593a613d2687c11b023e048c0414d0d805636ba681cd4b15f5016657a82010396016245ccd830f2222e264fc4b1097a327c58049db99f6276c5964d01807a3012592cd6f142928fe51f8b24997732ec6214941896e2502371c0a30dc533de258850099e3117c762407f8436017c03f4ceb989a35bc45b4cdb8a8607ca66bc39d11f52aae7238aaa8ba3208c2e84753840e2b9c43f8752893312c424c4cbf8d362b6a164c2c915e1326672485d48cbf04c432f4c8187ba20fc16944af932a12ba26cc51d09b12e1e0528b48947f2e1c51f43cd879a2bea637caf3137a1acc41f8ba48e932bd40e185250e9114462928510971b2e3457d861d15f9245e48b8afc98d72f5437d4c3399fe1b5a148c2911865316633a86d698932cb45eace531cb52f3e1c6820096cb0e742a188e293c7174c642497185f2208416a43d395f610b41e98206804b)) (q (ReplayFast.packedGroup 6 0x3104294839e830326d40c0464d957224e2324c1d30bc914e65c68ca0888314e447140df8ade2ca406f413d827a110231dc4ef19b10e7e38d864881bf332431d409f873e027c5808afd17f6037a1cfc09f16020e7c3cb852d15e60e7c4748acb013e2c040e98afd0a8619344458afc8c9b1aac2858afa8a7f175436c833919a6187a1cfc09f16020e7c57d8b030962074c54b8afc873f1a4c57e8af31606027c58084b10c9a2bfc61388ed0d560e7c29f469395fa150c57989bd0d662c0c04f8b0109622bfc3c581d3107e19e44f284f307361a4c55b8ae88d2723b45ae467d80aa3582339c8890fb1197e2a5827286a3223c2678b450e1631041a885fd0c91196e58184b113ca2d72144c28b11120a222c1cc491c8e175472d8b130e3615bc199854b0b063ca46208b45111e174475a8ea712b6300a326c09f1602074c4f08afc826b1c244478b13026919262b7863b9e5218ec19946178b52185a2f9cc010be518ee2c1854a8c63161c199462b9e1617ca311cb13168a187e38d8c410b523ca430bc3330b06161a1a7ceb9069d11ee23d871c8c2311ec78e45fd95821c722f9cac11e3917c67568ebe8bab3aac38745d19d563afa2e5c5fd0dd916de2fe86ea8017002c37545a99eb61c622cacf5b0dc1161e7ad86de8adf3d7438c454d9eba1b822a5cf5d0dbd151e052863a8a7f2b2c2b743698b7e0da21c1c02907050e56006839487530ea4581453d8516350a26cc4d9160114b625889408187030c57b44038dc62bfa1a3c8e90e5d0cf628783468483100c19e4025874200920b8c24102e1148e28785f08a3f0a1c5ce438d801a0e3228cc6bb0a7d14466a88afc8a1f175c38a410d821a0414213450d83ce21ea144c28914651406267870a874f12dc28242179cd2085c45188a1074d13d6034847c84ab265c1da409f813e09545814383841e0e0c3a283dd139913be57a860b10a9065657a860b0f5d027e57989bd08fa065404f436986d21a0a270c217098911f657986b3063d11060a1867e87e7070c41543ed80d20c7a1e2c7331a090efe57d860d134218821d3c74b036d0bc628c858708fa0bc21b5cca9032e0802189cc590c1d0bfe29182fe861b157c2f0430580ca157a0f3c8d30f06079a099caf10d32047c09942c58fca1f5a160cbd514590a5e6cd87ed1b3109e60118021122d085e087811b1719006e09081231719006600c801b122d027e10b8235013d085e04f8af303a601a457e8543156e19e42ca8745058a0b0a0fac505186e13cc25b87fc83cf24fc47041d59c7a310c2ea8a2c826f094433e4131826e04c433d4135968a3d7443b409f813e2bec09a8afd03570e2c68d4135813e2bec0d58afd026204d418c854307162bd4410873b1a46283c1438c36838b007c44841ab95e6074c12a809f038a2bfc57d8afd0a860e2c3ac81ab194e2bc403485e1098e07542058bce83ab2bf42a18aff0f16079c12641ab8a862bd439d882117261e2c41f8ab70cf233cc0e9874b19aa1d342f089a3096e06ac0db87b910be291c6458a1e838b027c57d831915f906f60d48a7081c707546c6409f813e06f457e854300122fec57a886d132e038a0decafd013e265c4368aa111aa196c3a58af311aa002457a8bfb0a8626f469487c91489038e09b813101c60c6433d40e386322d8c61b409f95e6074c04f8afd0a86038c57a8a41037a01a401481f5096e12c414b87fd038907d657e8aff15e2095425d854300560c2c585863104f20b0418e41e784d209dc16141c595ea1cec410891f18421acc5208d230616079c27a8c61040e2b9c40b864d11920862071c1c3037a038c57841bd837a150c57e41bd956e0c1455b878b037a23b45798c6f1726019c15f8218837b2bcc0fa84b1096e070c04f81bd04aa3d7455b878b1d8a3c5c5788069172619e40338d3511822e3410b889118de325c2ec88cf1a7a28cc4a48c4d1e0e394c57e85fd0c36360c3768e910a5207145208d211e620c640cd8e3d11761bcc6558d8d0dee18ac5d683a6860b2bd44108a410e7633cc691891f15ce2bcc3c5883f057e33520fac25515e62bf457f84bb03862adc3c580690cf209a44608305081614340fa831c860b2bfc2c0856885a3164c2b841c597261e2c41f836a813f2bfc12a86e515e22bf45dd8c6f03a60e742a1846d05a22adc579867900d203fc46081c5107e1e2c0158af105de038c10b821b013e17cc66a41c5820e0712168cc3718de2bcc0e986b3156e19e441f878b073a150c28284b70ffa21743ed89190e822b9c18041bd837a0b4457a800915f90b460e1827b05a212f41a1899710da2bf40048521060a2d3c092830d0c2e152c18983b591aa2eba0dec1bd15ea1cec4108a411a460b4403483bf15fa2bd439d8821123e290457f84bd15e62ecc2a38af510421e2c41f867903a61acc4de857b0a9a206c316875d15cd0ece65886d309c20fcc33a8d2e84f724cc4b241bd833209ec57f84bd15fa27940de427b8f162a44565827a837b06f45d14305826e197a168cafd03a60b4216fc1c30a210b2646a8ce084972bd468f88d3186506560ca82c904962fec57e42c9876a2bf2125cafd01be17420cac195016a12f40e981b915f9065605a8d2d04962bfc05a81951602095425e869284971e2c55b87f1059221341258afb134214f425e81d30a0a14341d1893307da) (ReplayFast.packedGroup 6 0xe7457b854303a626f44748ab10cf2141466b8915034a131c35b887f081a12846408577094a2b7c095816a8e9f1d3c57885f315ea1cbc57d89a114821834579869b197e29d45338af71666074c438830b09b22e5c25287370f6109ae36c8ea70be2334c135474f95f62bc4579869b134217cc57a872f1482183457b81d3197e26f447486791562299c27c81a517be15dc1ee84d90dfe2d02046cafb15fe241c046472f95fa1cbc5cf8af68e5f2bcc57b8afb15e2138457e408d95f62bfc2aa808d11f10d4662483508b8f0c2c2e3471d86ce11a423142a980320aa41fd468b82ee08e43454719992a0cb458c8d6f1a3e175c6bb8af5142a1c6409081e68e3335bc64a8d1f0bae35dc57a8af1065a352c50a471595fe0c1c21a8b690802115466546a58bb235bc14d8d1f0bae22dc6bb8af50d4a2eb40f38b190a450bae17082ea8dc71b8c579438991d22ac448841bf837e0e2403280f9126117ce57b85f316022bf40e98c3089572bc434d877d161d0cb66b78d1f0bae35dc57a8523065a12aa370c1d31861138634d86df15b512ae60289fb1ade2854602846f9166079a0f7c01909c1022e5568bef09561eac370403380e62bc4045803308de07ba2f9cafb15e62bf457b8b0115e217cc3714425884a2bc2370c9bd11d22b5a2f9caf115e62bec3708cbf15fa2bdc5cf8b00888f38f457d8e5315fa3acc75a8b1b088e256c2f9470f996232ec13c801b0cea0d52332ce3d15f6394c57e865b09da007c4698783193a349c332465b9956394c57e8b270cb51bb658186e5096212e4612840b08120e8c6a746e195e22c0457b8afd15e62bec37086e396062e7c35084b1074600b43f046e195f62bc45798afd15ee1b7c580426b98823ca45e4826a850b394c50088dd05091b7e5cf854303a613cc5e683a30fc111962a181d308c91a966b78cdd0ba11a862a184b10fd11a4e1aa8c848ce712c44c3466b853616da038c071042900e605280390a8d18be08280ff0d4a17e2084c1090f4610fa2a7c23d0f8d1366578860d0c5e2f1416d44658c6613ca21ac307014a242c21a414f95e216bc10c814f0b4105f6245846508c5031e11f82351509025658084b115ea13642a780c70a3a05f42be823d03920b9c04a41cb839620aa32dcd6f192a2bc46428611003608b45b78ccc8c772bc43508a7e87d3050c2d742eb85d60fa2308cd6f190a09e400c89171736184230bccfb13b609e400c8b9b1809184658c82e48c1732545038af08be7238422989e28bd734dc635861d13ad154e2a98218873f3c5c1cf45d1975a283419744c183b613022e3c1dd01f21282277cac3158e2c3a1c1ca8116510d7678586110656185c2948f28865714a42fe42af8dfe0aba15ec2e705790c9e75385f2864b3a8c2ea8ea70be2188a182c58706650ace74b8b451d4e1742128cea7156a346419c861e849f312409a42498a2a2dca0e7c3a103a105564de8ba4828726f446a835c826f19cc2eb4099813e026412489048133050c57d8afd0632074c57a8ab715e619e457e814315f60e3404c88d5056e30c42a18b010e760e2c2f08509026e12dc5f28a0517e9050e04f8143049224120a1c09915fa2bcc04f8679156e050c0df824f197a0cac5fa82fd0e86195454e4143956e2bcc33c809915fa2bd42f58b9f03a6150c25884f313ca26f446a89970caa0e641cd832710521d0c5fa409995fa2bcc04f8aff137a074c2a186930cf22adc1cc8099013e1a4c55b8af30cf2074c57e8aff11da102420586e10286074c1d08633064e089464086de8287353c2b08bf519021c5204cc65b160202645798afd013e1a4c1cc8ab70cf2150c0e989bd05de1bb4127832b15c22fd407080dd15be1d142af83ef09962f4c0f0876881332bd404c8af515e62bf404f869307322adc33c81d30cb62c04520873b02861ab435886ed136a1d5417c82250e861e343fe8bf510ba094415984ef17ba0c1423541438cb62c040e78af515e6027c3498399156e19e40e98a410e761c3c0aa86b112ea259c37689b519060adc15f82f90e861e3414988f310ba182c33f897b0286171a0aacaf50e1e1cec5208af3013e1a4c1cc8ab70cf2074c4de838315c22fd41ee87410e861b544d788eb12c22b9c67383fd024e19ac4348cd504321eb40aa8a0514121a0a0e7caf50e762904579809f0d260e6455b867903a626f41c18ae117ea0f743a186d511d62b9c673821d024e19ac4b880dd039e00b204cc73b13462bec1c68ca70bc211e41c584b7098e157c09b858d01322fd4640897106d21d0c1928a050e9626d40aa424f849e09445ee84c711290e0e57a873b1482027c3498ab715e619e457e854303a608fc127825117ba18cc25b84c70abe07d42c6806507061b8c5b582ad05f218ea32dc09f0d262adc579867915fa150c0e98aff09e60e841cd865b064e23a45708bf507ba1c563a186de8e1f2bf404f854303a60e3465385e10716131c09b858d05d20a02371c679137a1b8a376c2fd136a2dac3a189cc8dd71e64527439991ce0e62371c9af16022adc33c874f19aa1d2c43e81b7035224e2370caf30cf2027c06e8b3d05fa26f447684090daa07341ee8cce8dbf19e44de8399136a1b5655b8c7313991aee41e8843161d11de7598b1b0b050f9e64684c516cd0f461f3847707a11a4e1248904864b0c94441867e873f))))) (q (q (q (ReplayFast.packedGroup 6 0x18e0b68a270e821a243f68afd09e2018a0b6cafd0bb235bc3358e3d1b5e0cec41b8af115f626842f980e718121a742ee83dd15e63cc460c816d0be62bec5208af10c1a072417388f910da0e8c3ba890d0b4216bc17b84b7103a141c0f5842082db3a4426785291e2e38f40b68e531851067e2218388828f2bc457d89a1148218345798aff11f227a41d18d2b15fa05d441a8767105a051c40f84f1033d051e57d886d14822684306867b15fa23e41d18147096e1f9c57b414795f621b43ba8a9913422bcc2df82f70e9604c416389c1028d067e25b81f282eb2bec57888f91132268430689e910da290469f863b0e960c243aa87310b7d018e031826302ea07ac60f416d9e0e2bcc4de8825171a33ec0b686351d4604d20b6caf302a905862c08af115f626842f98a410c1a039c5798c090d3a17741ee81c905ce1b140528c471692096c0bf81eb02c22bc430689a10d8a02945cb8d3f059e27bc2528a6314da1e244f58af682c32bc457d89a10be629043068afd099612dc17b84a50fda0f740b08509074214ac55c82670cf21d043e841618a862bda073c16103ce039a0abc4b7091d039e0738afc829f27ec23740e795e2058457f86a7029e05b42c08815090a12dc3728af5104e2bec0ab8af315e226842f98af514821834136827707e22a8c143817f01cd055e5788aff0d4e2bd457d882713422e5c2f98c5d090a2ae4520860d15e631bc4de8679033e08640ab81630ebe27620cfcafb10d226cc33d416d95e22bd40b08827029e17cc57d8a410c1a26843538b9703ce2bfc0cf8581097a054c38384bb11da10242058ab915fa2bdc54189e5074618cc2fa836b18b6069c2f1816d0f96086440684f6833f2bd40b08afd05662bc42f98afb15ea058457e8af313e2347c64a8c2b1956394c2948f171342209c3538b971d8a3cc40a78e3d1ade2bfc7488af71a6a1bb478382e5007a1a947518c29033d0b9657e8e911ade148c7298ec51c7a176414d85d7116e360c4a8832f18523a8c0cf41e795ea2aec57e419f833e33ec6248279003619d419a419f9c7a17646b7866b0536175c45b86f3106e133c57d81351d662c6c0f3819f0b050ace0048af681bf14a478b8f31156a0b9406f416182c22bfc1598af115ea17cc57d89ab14821834436867b15fa23e41d1814f15e619e44b9897f12da00ec3e181410e962bdc0e987e70dc6103425b86850c76250a159caf115ea17cc0b08aff11f20e8c15984bd10a22bda159caf115e627c47628e3d192a17646b7829b1a3e175c45b8daf196a2bd42f9816115fe394c6148afd0cd61bcc41b8e8f099e053c69a8cab0a460cb430b8e471cb61c3c74b86150565106672d853885672ad415982e59d463a9a159cf311e2e14a430a80df968a1c2c1ac871b01bd058657e814f02c2205426384c90d6e0acc4438af685672bc42f98daf192a058457989f11b061d746b78d1f0bae35dc6c68e3d1402391c2ec829b116e32d455e826b0cd61bcc41b8c6b029e1b9478387c71e6232ac69a875319763a8c2ea875905c907562948f17197607542ea813516261854159839e85cb3a6475385f10672029c1cf4161829e2bec5788ec515e605844818f17083223b43f08e53074638f464a85d91ade0a6c68f85d7116e36bc65a8c290be614a47518af113e219ac37988371e62053c57a8afb19560cb472385eb1cb62bdc69a86a10e1e3c1c16082e48833053c0b08af115e6160457a85690ad612e425b841910e22bda20ccafb15ee074c18583f085cb04d47598b1b0c2a0b92159ce9105650fc657b8af10d3626842f98af514821834136827d1546084c0bf821f05ee0184252416195e22bcc34d89f115f63b142c08e3d192a17646b7866b0536347c2eb88b70de636bc65a88371e62053c6bb85f31b0636340b082f907e223b4204840b1ca628ac7518c2905b626f433c87e119560f741d1832d0c4e05544ce84fd1c8e17ac30c8f1704d62adc1ff87410fa21fb412f826308323acc09a8f070962135426543f195e22bcc4f88afb1d8a160471e8c950bb235bc335829b1a3e175c45b86f31b5e32d441b8f31029e17cc38384b91e2e3c1c2948ea319560cb469a8e470ea62af463581d5026a3acc58d86151ca60b96748858284d738f414282c082c32bc4579869b15f626842f98af51482183420086bd1a7e09ac47689bd0cf213e455b848902d6058c24a87d302c20514414426b8be62bc457d89a115ea2bcc34d8b971a7e18646c189f11d8a160471e8c950bb235bc335829b1a3e175c45b86f31b5e32d441b8f31029e1c1c25c8f171e0e32ac1968e47157a31ac69a87531976075475181350baa2c6c30a86351626079c74882970e360b9474b826a829f2bf40a78af30b8e2fa42f98af115ea209c57d860d134210045cb8d3f0e962bdc1858af5104e2bec306883f0cf22bdc0e98afb15ea29041c485fb07e211ac5258737092a2632244c5af07e231da0a7c5c715e61cbc2f9883f15e21a643d08af5104e2bec520860d139e2abc27b85f715ee074c0158afb15e218344d084891a7e053c1f88b33092e29ac01b475d9a3e35bc3138caa8eb332ac68f8af51ade325431386648ea735bc68f8d830c4e2bd458283548e9f03d407c855e8b8f2bf43a9874f15ee221c2e380f50ca51d4e57e8af115e61a6c57d89a10e9e17cc57a8a410c1a) (q (ReplayFast.packedGroup 6 0x268420388e90c5e1baa039c26715e22bec0be89a11d8a3a4457f80331c7a32542ec8af71a6a150c09b89490b6e0acc1d188971e62394c3508b011e0e240c78b852900e62bfc0be8afb15e2099c57b82b3074623ec01988990d42150c0e183430a1230dc25b8af706162bc40e18c711602150c4d084a90af2084c57b81c30a860c8c40481e3005221d42fd421393da0be40f18af30052084c5fe875700ca09f4168827080e72bd468f81e7105e183439d8a4103360a1c63281eb143e31c40fa84b71b5e2e5c47e833b15e632ac10b88bb13e21bdc2f7887b099e32d46248ea300e50b461b28b5e858f14a458042b393422fac09d869d110d07de57d81f715e1099e579817d04ce0e8c5788afb13421a6c09d426795e600cc57d8af70a86074c0fa8af102fa1a6c5fe885d0d3626843f8813b156e19e43c6842c83e705b45a241af98ba2b9c0288c21035d05f6579817d15ee150c0f9839d00662bec578821b19ae074c35087e7186e12dc2638d170ffa04cc4d089ad0105093e2b982d082fb2bcc57f86e5160207cc2028af70a860e740198afb15e2086c66b829503a61f9c5a18c37096e131c68b86b702660c8c4d089ad04e21d2c5af81b70b26218c127817d05c5093e5788af519f21944212421b8d3a1a6444341f383e62bca0fbc60910961f2c34641f380662bec57b81d30a860e744f08cd70fd230dc0f984b70ffa2adc2638af115ea183441786790d6e268464089cd0e8212920f9cacf073a2bc457b81c30a86315466b850903ea131c5798af70a86070c55b86790d6e32044e6874103e60b540f183ef137a24ba0f9c6a7016a18e20f5caf10ca2107a0f3ccdf15e9054e261815282df1b6c524416d99da17c20b3cea30ba9039e17380e6826b3434390413184da360a073c02b181d00ce0198afc80c700ac6074033826200cc57b80e70386018c1ce85430f0e30dc62a84b715e22bcc2f98ab70a6a20fc57d886d18ba08240288135163a350448c41478fda22f2098c14702622bdc263806309923424073414795fa2bcc01980e700c62bfc2c0839d1a222bdc0e185430be62bec61b867915e226841cc813500ce1d0458e87fb0312318c3f68b86826b26f45dd8afb134219e434c85af060221a44d989730d1d04c603180e715ee315457e40df869a3342039c07317c204d2039ce3d15f6312423b813480c7039c0e482e700662bec031837715ed018e57886a7134217cc03981c90056280c578858115ee2bcc4de80df0d4e2bcc4de8adf00d219e41ee8161177631bc55b81c905ce204c543816717121d1410c800500c6083c2a18afc81bf2fac3558c3d069a200a039caff0a6a2bcc6378bbb076a1be454e83e9069a205c0b7406384361ca433b80a100f201ac0684039823a04c431c403395fa039c019883918aa2bda019cdaf192a17646b7829b007234842eb88b7196a38f40738cab15e22bcc4f8859b00663a3c6248afb0be62bfc335833b106e391c55e8c6b03923b140318afb15fe21b40e482e70aaa23645478afd014a305c60c807318121a742ee83dd03720dca031c0df052e33143078c431d2e018c0a340df9c7a3a3c6248e4715f62bfc7478c090bba0f7457981c900c63b1434e861502c2394c20c80de828f185406f4073939e289c0b986cb176e05fc2ad403395fa039c019883918aa2bda019cafd00e60a5c6d78c951ade039c6558af115e627c401c8d21198a183c0a385f318323c1c0198ec50bb219ac71e833b0536175c45b8cb5106e166c7238abd18d63cc475181d480e7039c60c8f0702da12dc0198ec50be6051c2948f17192a17646b7866b1c7a36bc19d829b007234842eb88b7196a20dc6558af115e627c42cd8e47157a31ac604869d0bba0f747988afb02c201cc0dc817f0c6a086417b81e71d4607aa039caf101ce17741ee8c090d3a05840b6803315f6268476281470b0232542ec8d6f0cd638f46d7833b053600e469085d7116e32d441b8af313e232ac2878c2b03923cc417385f304b601cc052809b1066157c10c8027000a07dc4708729142a34cc7238355157a31ac75181d483d73a4412741e7971e228c36441b982aa2bca0b6c03315e22bec0738af3103a23b43f0834315ed00ce5788afb01ce1604604869d0bba0f7417385f315fa306401989a115e626f462e8cbf11d205b453c817f0e5a096c41480a511e100ce0738afb15e22bf460c80390be6302434e85dd07ba0724173803302fe05b64e78af3197e058453386af0e960552019caf315e226842c0869d0be6096c05280331066149c4e78af3197e058453382190e9613920b0caf3137a209201cc0e70072051e25e8af115e6072457d806303722bf2031c4bd005a1f841d184fd15f900e657d8af10c1a039c604869d0bba0f7457981c905ce17cc4d081470b0200e441c845f08c200ec40a8aef0a0e23e43fb80eb03d61c5413180d7015215740cf40399d8a2bc40738c0903920b9c2f985d91ade0a6c2c08161093a1d9c3b288a900c62bc40738af302c220b43b38761106a2bec4d085f314821834604869d03920b9c4e78afd183205b408d811f09e227bc5338a6b14da26242fa872b0a1217e40f5803917cd05b657d8af10be6273c52082f715fa16044d080e70b5e2c7c052825b03d6132c2b189cf134232fc47489bd14ce2b1c3f087750d06228421a8a2110b1) (ReplayFast.packedGroup 6 0x208c57b83c30a8614141d1839d025e23b43f08af2825f00cc5808afb15e2020c03980ab0b7a2b2c2c0856881572bf401980ab16021ce457d84b7010601cc51386af15e2132457b8823078616f42a18133025e15fc1b280650052018465241338f162adc0338af2825f2bdc13e827704223292055cafd15f600cc041815f00e62e9c055812f159612e4204840b0962072c57d813f14560e3a097caf11342208c57f865d0fd6235409c8af504c20a92055cafd15f600cc5788b010106208c0398af707862e9c4d08543025e32542ec8af71a6a04dc4a485b7006601cc041815f1d8a06140558b0115f614a478b8af11e0e3cc45d38acb1342208c71e810f024204cc5cb8635059217346568af51a423a44467850f067a17bc11181350de620dc751887b06a104be0978af7010601cc57d803315e2208c4d08ba703220e8c0a6817d15e50646041807309922bdc5788033030a2bec5808823015626845d381f704320534319822110fa2bec43484b715e22adc59887cd0e86014460e81ad127104be5db8505074607dc10c88690ffa08244e981af15e502ae57e8afb15e22c044118af7078631743f88cf9174e268405584b70eaa0d0c5db8603025d02ae57d819101562bdc5788b0115f61fc405a8ab710460864434814d166221f41d187430d9e205c3c0412f834e04ba0c8c13315e502ae57887f10f162bec4d08b01174e2b2456280ab104607dc09c842d0e6615e43a186af100e1ee4366418595f62c0457880330b7a01cc0418acb097a12ec55c8ba7030a23b418041858066020c0398acb15f62c0457885bd0b021c1a0afc08300e62b2c57e8afb0066057c3728aff0962061404186a715e106163f58af50a3a234460684ca82bf057c57e417d82660ad20afc08300662bec5808af1073a208c57b83c30a8614141ce8afb15e22c044118af70786150c61b8af302661a9c25b87fd17fa08620a6cb010786150c0fa40ab8e7a2bc2041c07300662bec57880ab14ce29d4041815f1a1e053457b89e115f9057e0af81c91a1e34a457e415f95ea20bc3068735027a2bf40af8af281072bf404180ab02fa2bcc0afcaf115f6138457b408395fa020c0af8af682fb00cc578817d15ea20bc0418073015629d457d8b01128e290439d886915ee221c34e89a115b22e5c0ca821882fb07240be8d2915f905f60418073015629d453b803315f606140be8afc830b2bdc57881c918e22bf44f6854305f22bcc57889a11602124c3f08bfd0eae0e8c2168219186e21a441d417d81062bdc0afc1c7110d020e0558033010605f4579414d83a62bda09ecaf516021abc5208184825f0534425821881072bf457d8af3006601cc055813d01062bc436f8af681072bcc53b8af118be29d453c8a67025e2bf457883a315e629bc53c81c903c62bdc2a181f501061a6c5fe412f96022bc457a81e7105e251c520873b050e04bc4538869032226fc4d6815f0d3a32041dc413d95e62bc403980ab027a2bf457d86df15ed04f65788afb00e602ac53b8af30fc229bc53c8a6700662c0457e813d15e200cc03980ab14ce29e45378af30392078c53b8c5f14ea2bec1ce87ef15ee071c2a189a1190230dc0f58198827b2bd4417860d14821cec0d18191027a0efa0f5c5c30771068e32281a3006d06860d481a1006d078e42783dd19c9066657d8af1109608643a58869034e1bc41e289fc82cb195c15740ab82ca02ac57e81d515e502ae5788afb0156066457a803315fe1fac34e888715ed07565788afb0dda2bda0b2c03315e22bec4d0819915ea20bc05580731602079c57b8bd718e21fac56c8b9715fe240c57d8b0118ba2bc44d08af50c1a20bc0f58af715e626f40b284b713a6078c016882882cb2bc43828b0115ea20bc39d8a41032a1d2c306867f13421ec43fe8a9b153e12940b18779178207ec25540ab83320594579803315e22bec57a84b101562bfc3728c25185a2bda0b2c03315e22bec4d0819915ea183441781eb160207540f3828715ee2bcc33c8213097a30b45d98b7b02c9084e0cc8af5160236bc71e8c950bb2347c2eb89490b6e0cec0198c4d196a20dc57d8af301563a442678af11a6a066c655853d160e31240b38e470d3626844178679137a27c430681eb03ce3cc41438af71e0e360c55b8c5d19ce32040f18ec516260e7c5a2816d1d2e2bf41d98e531cb5078e0e38afc83ab01cc0198afb15e22bfc3fc89750fd506666958af703320b9c4f641c781f203d432941999d462bcc4de8f0716022bc434d89f119562bec4d081c91b5e01cc0198e3d192a17646c1861b0fe219e42e5833b18ba2adc57b8d35119e0a2430581e3129222ec6268b07196a391c41b8abd18d6059479881d51d8a25dc36a8afd19021d3c62a416596022bec578869b17fa268425e819904f630b43fe885d0f1a081c30188d70c421bfc38285af04e232940b28a9b153e071c35d89cc83c7233c5788af313e232ac6d78c951a5e34844a587bb0f6a2e242ee407380e62bf20bec791155e2e64491407395f601cc019817d15ea02ac579417d95e22bec03989ab0066197457988d50d362ff460c81c916022a84436823116a101ce57d8af104ce01cc109807304ce2bec0be81e30065084e58082130d3a1a9c4438af684272bc447484b1134217d42da8af683c72bc457b81e30d3a1a9c44341e395e2))) (q (q (ReplayFast.packedGroup 6 0x84c10b865e84e33a44650426b965205bc7598b1b198e0a846b140e38282038a131cb4506b21c6c0fb8263066508c6793823083c73a8c0f142678bb205044a485b7035a1bcc65a8837022a07547598eb5163631244ad850c84c73104109854a84c32bdc69a88cf06a9050e4a68b2082470474091814282132c0c0828108826f176409b8af683272bdc603819284a33cac24d42319e56173a111cf290b29085e794854c84273ca424d42119c922af20fbcf310add07d679885a883d73cc436e41e79a6e17520f1c6fb0ba9075626785d4837334dc38441af8df61c2a0d6c50f0bdd069e45d85ee83471b4c516419999623a62003c00715f9065638083e882a7054c581415582aa2bca0c8c95115ed0616007839482fb050469a833717222bdc66e88890a4505d62a98afe82cf2c0c5448aa50c8502366b78af7192a176469a81371aee32ac305808c82cb2c0c3c88596829b2c844a788fc81870c2c061414185122bda09ec4bf10a104ce729851080e7181c252402f805e2bf2019c66d00e500be019823d005d00ce019817d15e502fe58189cf0d5100ce581803316022a44017823f139e2ab41c040ab992a2bc45798cab13e2189a046cb25119e0cb2019c02f047a00cc2f989f480772c0c0cc864680672bf471e8daf192a17646b7829b15ee34d409b88b7196a2bc4017823f0be608f4117823b04722c0c55888e91ca630a40e98f310cd60cec41b8d831aee363457d8af31956182c4f8816512a23c1c5ee8a01050a12dc2b28e470bd60b043258a8f1d22059c74b816d067200cc64a85d91ade19ac71e8daf06760a6c57b8d35026e22dc65a883715e200bc11f85f3047a08bc11d823916062ac44748e531852360c6bb8d8d15e627c43058cab12a228042f58e47050a0b0457d89bd17ba12dc3258a8f02ce05947838e911d2e05b419c86790d363cc401d8af303a618dc5d48ae880773b1401d40339e2e02ac29488cf0c46187c762897d011a00bc11f8b0311d23cc45798679137a2bc434d8af70a8602fc0a08af30cf22c0c5588ea315d200cc1ee85b109890236690865b1d46023201dcf07050a3a5c751803b02663a9c14b838281171c0451d40338e120942017c02f0be62bc457d80331606273c565808b15e502fe68a8afa8077394c751860f050a3a5c0c8403996062ab44e78a8f11b2135a017c0331b5e053401c802f007602ae6b78c951a3e175c6bb8d831b1a17cc2948f171c7a176414d88b7196a394c6148afd0cd60cec41b8afb15ea2c0c5788af3195630ac4f887190c4e3cc457b8d351c8e17ac142826b02ca19947838e9902ce05b419c861f1d4602367538d1917c214fa01dce3d029a00e46d78af11a3e32546158cab0e32391c57d803316062bcc798869b13e217cc01789cf1e2e17646b7829b0bae22dc65a8e5318522bf44d08af51482183457b8d35110e21c40b286c502ea06140528ec519e2115401d87f7034e0c1c25284330e6e163c09e402f95ee2bf46d78e3d192a17640a68d6f0cd60cec14d80391a3e175c45b8cb5106e394c6148af115e627c4655832d0bd6391c0198b03032a2bec79885231d463b142708f0701562bc40a685f300662c0c01c8af515fa2bcc57d819509c2023447489a103a636bc71e8c950bb235bc335833b0536347c2eb88b7196a20dc7298c2913e232ac19685eb1c8e3cc434d8ec5061621c426c8d3f15f62bc430688710802394c72d89f11d462bf429d8e3d192a17646b7829b0bae22dc65a8c290be629045818d35005e1c3c55684c505821c2405f848911a60d52055cd830c4e34d4142826b0eb2059c58980aa832b2bf40198b030be62bec01c8af514822bc40ca8af683332f44320419591d22bd430681d315e6057c4de81950c6e0a046408ab10cf2055417c841307fd0656443812f08c221420c8cea71e0e02ac0998c8503de2ca205fcb03139e394c71e8afb192a2bc47838b13017e02ac74b8c851d22399c73488d9151e21b448d892d0aad061672d8e3d192a17646b7866b06760a6c2eb88b7196a20dc635870f05823c1c2f98529030a3c1c58185f3139e14a471e8afb192a2bc4748832511b22a3c436891b120224b474c8b8d11fa1a4a0c2ce97064902fe7538f07015604cc2238b2880732bf40198b0315f62bc4579803902ca2bda01ccafb00662c0c474803915e20b9c0e480bf15e61f8444b85f30e2e1a742ee83dd137a26845ef8ac7156219e4213863d139e192c1f08a37030a2db457b41858cf22ac447487cf0fc61d0c2d780510a8e0b3a05fc033160600e45788afb197e2bca01ccafd03920af407a80f915e217cc0198b0312c618dc57b82e703920b6c1ee82bd0d3a06e40b0874b155a2bcc4de89cf08c2116c57d854315be30dc0348039185e02fc4408a190e820fbc10c872901420b3a01ccafb15fe26ac46c8a8f10da13ec0b9803906e505e613c801907f60aa42c28263169205e45ba413382da04ca0a6cafd00662c0c5788afb029a2bdc0b28af282fb2c0c5788afb15ee05965cf84e082bf1a6c579414d80662c0409fcb03152230fa099cb4506b904be59a888681573c1c5808e9902da3a9c5a2835d16522f840b7408382ca2bc2039c6570dfe216a019cafb006601cc04180ab159612c457b812f15fe2bf40ea8af2825f139c57e83f315e902ae57e8af115f600cc0418b010156) (ReplayFast.packedGroup 6 0x1efc137874b0115009e57b813f005e0e2c3f384b715e626f42a181d30ce62c0457a89a30e762bc441782b50e962b940db81630e7e2bdc2a1813f00e6074c017867316022bd44d1838b0fce12dc0db83070a122bfc2c0823d18ea27b412b802711da0d1c0718432804f00bc09f807315ee19cc78381d3071623ec3f384c71a2e3b146558daf1a6a325468f8e3f15e22bcc4f88af51d222bfc7518267162608f44f68257110e192478b84b7137a150c58089a30e7600cc30e871106d201b401384171ca606b20b1c02f07162bdc0e9813f0a86142433987e7096e2c043a582f30f6e2adc33c8293043221f40d489368287310410b411d95e22bcc4de833081db33ec650839481c711cc076407395e22bdc09f86a700e502d61ee8154806700cc017831915ed01ce57989bd005e0c140e985e4807b0474039403395ee074c57a83b502522bc40af873b105e2bcc4de808b192a347c69a819b15ee2bc457a882f048600bc1c5813f03a6150c2848af313e232ac0d389bd0c923c5c3398f07076a04a411e815f0a520ecc2eb861d0bb200cc55b8af706162bc457a882f005e0e2c0e9854315e626f40af803d045219bc3ab82af12c201a41528934807b090c7518af7007a325468f8d3503362bc457a882f005e0e2c09f88fb03a6150c28487e7098e2bcc4f88cab034e192478b86731e0e0ed4094815f0e7614a41d985d90bae25242db861d0e960bcc0db8a9f15361efc150821911fa0cf45d6834901c6183471f883702862bcc57a8af1102e202c564856d016a144c0da41439b5e345c43d8ec515560a1c16740e395ea2bc433f837102c61de456e81fb134d00ce6c1861b060a038c6d78bad059a301437a820d02c21d5c0418659006607f44b489a51c7e3a444ab81431d8a2c9c1cf420d95e21fc455b8679137a074c0af874b05e606dc3db87bf0f7a0a4c3c68b8904320b6c43e885f0352081c538896104190a960438d52854321f40d489390cf1090e57a83b50e760ecc09f8af1105e00bc1c58a6714f22b1c5618af70ce6074c2a1815f025214241218a2315e60a9457885c505421d5a152cae5054a12bc1b543b5827e00bc580867315ed0ece017838b096e1f9c57b413f87662c0409f43b387662bda157caf1023e0aba1d9c6e1005d0b1e01786e106320b1c57a439f842233ec64c8289072b078c0b683b48347328c0d1427386720e7a0d1c7c11912068a10bc217117e08c41ca41ad858206b465a8ea3185233ec1394359989223744478ca1168a3a9c1ac43978bc214241cb855e86b32ca41ac439f8e3634641d9435986b2332423d839e876b2c4c5a2871b076731041cfc1f7073d0d6e66483b283d707ac1ad43b3842622fc0f58f2706b70d6c199439f84260e562a5833284e7223c5a2827284f72adc1c1427384e63104791832b04f50e3e651828919123282064c0c9196e01521c1caf30d660c021becd2516050dde452842a829b30a446e814c86d7181c433414d9d461f040cc81e302990d7e7478cfb15fe06bc650809f0c2a223204cc09915ed0d76294821286a3026457b434399fe0aca167c7c103320b3a0b2cea302c90cbe5818581047a1c1a172cf170a52098a162c23f102616aa0f9cc990512078c0f942658a762f4a119cab1057d07ce0f9809e82cb20dc172414d968a027e5898222813302640b280991606053457f809f152a074c58082c5152e2bf204fcafb05d202645818791029a2bfc54a81d3013e237c3b68aaf1ae62fc45808ac3158e2db425b8c2d04ca2bcc57a865515fa0df44f284cb0fce0e6c3028527115e214c5708b8504660f744878c7c858b12dc5f8426590622bf2122c2fd169a2bca0c8ccab1a3e33fc1258190846f32640d1414d829a091411b8b00848b091457e424791be1e3a122c09f029a150c0e9890509e609141238632838b0154423414d95fa026409f8b0116062abc0e9854309e60e6c0e24143828605320e2c3a101322c0c3c881d3013e0ba4051858b115e0b6c5c283dd096a05dc63e82650e8a0b120c8ccab15e61b5c0e28190846f02645818a9111d20cbc11b8a58865f2c0c54880be82cb2c0c55888e9139e059218fc2e7039216642ee431383c62c4c65081f304450c1657880b5063d0b9608a8c4905c90b3e0f1826281172bcc691808a838f071c0d5841c81cf039c35c4223988217f411142c795e21a6c580802f07162a3c4cd875b02ae21c463d401b84f2006c142831284a30754753888f16262ca468c862b04a1088e10982230609094612882cf1e2e115c16342cf88f60cba128ccc90e3e07d419985870426094416788be865f07d41098630864b301457c82b2861312dc4e7881c85d70bac01742f786161774015872085d70e2c0abcb0103a604a40ab87e685cb223c13142e3968a0b466208212856b2bc430382b4859f14a4784400b8582002a164c31b00150b0609b8984857b00bc1c9851508810ad63808370856734ec6808c6714010a1613c8019173509ae135828484e30bac1e340a79d46029a0ccc88f02da185413840a7833205b475380a6855f043c6b442a9992a34d409b8af102fa326c69d41a78bb205044a481a7111206b2152cb010e762bc441786830f621d2c30388d685431fcc3d9428999320d7a0d7c615035d0a1e72988dc850b3ad4594427398821c7c0fb82730a96084c5148f2484f7)) (q (ReplayFast.packedGroup 6 0x20e57e85430256020c25b888a8107020c11e80e700e601b446a8af113362bcc4de81d30be600bc2c08d1106122d6c07c80f1081a03ac09480ee8107020c11e80e700e6074c578815f00da17cc57980090252207c07b80f90abe342c2478c7b05f202d20aec81f096e1f9a095c1d3005e2bd4078855f05bd02d605a82da81ef2354578899b0be6103463d812302e903be40f88ca80db039c0e9823d005e0e4c0368af115e62bfc202858108d201f468880ef0a9e20543d48b5b098e132407c80f101ee118c206811b15fe00bc1a281d300ae17cc184812b03a60924074412b886e02940508215045a2bf4183821d03a617cc0178af10a860e1c032812900a60ebc45a8d550b5e06ec367815d1661046e57f858101ce08f43d4802f07261014234846300fa074c21d824901d1039e03685f3005e273c073811b11de219453d8aff060e11a4243411b81ce03d411080150026003455681d3047a17cc5798679190204ac57e802f0726150c08d8c1115e904ae21382070e861f3c26f8d090d0d046e07380f5047a2bcc0e98c81023604ac2a1802f072630440e980e701ea2bc420686010be604a45798697047a320433c8aad02d623a44de8b2a82372bc457989bd125d039e0778afd15e626f408d887f01ce074c4458af30cf208f426384c90abe1adc10e88e9190215da08dc8e9122503be0af8af081cf2ab401781d30be6273c11e839315e22bcc10d80ef080a16042348afd0932150c0738af5137a23a409489131102046c26384c90d6e06c45a140ef95fa03bc57f411b805e11a42c0840515fa0a5411e8393004e0af4127824102361adc22d817104e20f7a08dc1d3005e0e4c3b9846309162cfa077c02f03a6071a055cd3b029d01b657b806d082207cc08d8aff0be600bc5788af301de12dc258837501f203c42068afd0252207c2e080ab0d3631ea087c2d500122bf207bc1bf15f903c607c8af505ce06140218a03040616ca077c88b15f902ae57f899b02e901b6055806d01ee03cc07880ef03e6046c57f823d005e2bdc34a8541194e178426386b705a606ac57e40ab95fa00bc28a81f3074614dc284406d95ee01b40f9811b15fe08f401780ab03e6046c57f823d005e131c26486b7021e0e8c26384c90d6e01b401782e1167e119c231848b15f9043e16a81ab15f902ae57e83a30a422d9463a85a508ce122c12e846280db07cc08d8aff074601b46c18af70456009c6b78c950bb20a6c6558af115e627c40a088b70b6e0ac442b8bad0692046c57f86151d1e08f42f9852905ce2bd468f80ab19de1bd411b8af102362bfc2f988d9151e043c258899b0f36085c57e423780e6129c7838ea31e2e045457e8e53001214446d7888f0c1e0e3c7538272845708ac3f38afc845708f401784c709921adc16a81ab15f9085e57982e715ea0be407582ea821f0e8c3f38afc80db15d40f9811b15fe08f42c98571098e132435b8af700da1072041c10f010507ce0e98af68237046c0e98af682372bf457b83a3005e11a4202811b098e132435b897312da25fc25885f30612160411e8d110a86304c2848c3715ea06c62a18af30cf232045d585fb165622046aa822d103e2f6c1d68074829700bc578822902c20abc0a583dd00d20a9208dcc2d15ed03a607480cd01ae1a5463c40eb823600f2054c0a901b203ac586417396062ac44a2414597ee146208bc28b10ae30146778daf0c4e2b2c52e8c96810308dc0f9403995fa2c0c57f81db047200e45be88df002e004c11282e90486020458189cf013208e40ed803915c20f745818aff042e0ba416a82fd0f3a045c46f8a8f0e4e149c4368173132e323c33481b104320552040c22b15f6265c4e78af3028a1c5c04083a3048905165818aff11be2a3c0a2863e822f005c007801309a6045a10bc0991ade2bec2928d1f145e0a6c28d8f071c7e23d430e838b03b6085c1218b0315fe08e401c8b7d11be3b146d78017001e14a42608cab1e2e0a2c12f88b7196a20dc1af8257124a2bdc4588cab051622e41328cab051635bc1928d3519fd099672988dc84bf36bc6b78d1f145e0a6c14588b7196a394c6144257955a2c0a121c54315ed00e601c8afe84570e2c0ed8508828b2bfc2aa814505b1085e57a852506f108365b0826483f302640134117915e29f41004031935200c445781170429076604c8239178d0466174805d00b607e42c68118836f2bec0e489291702054657f899702a106d66558af31ade0acc6028337035b0a5c2f641a78472312a0a7cd6f175a053c2e8415196022bec436815082c7175c42b80991add055e2e585b70c3635bc14d405996022bd41658058827f15f44ff413996021abc3ce832082432bfc236840281c7028c17d858904bd022e57f802f17b20f041de408395fe2354578899b0be6047c090817480e712c4468406d805e06ac57e403d807a2bc2019c6a715e1009e57e802f15ee0c64578815f15ea009c017813f15ee19cc5808aa115e21974417838b13362e5409c81570dfe2bca013caff15ee150c09f81d3005e19cc5808af513461cec578882f07162bcc4de80270452195c0b080830dfe1d5c15783dd116a1c8c4d2899500d20f34043846b04560d8c28f83cb060e06dc0ec8a210d75009e57989bd15e22bdc2a1813f03a600bc3398b0115ea268c39d882f07161f9c28484b7004e) (ReplayFast.packedGroup 6 0x2bca057caf31a8e233c57a80d901d223b406f84b7015e1bbc07080dd0c522c0206fc8cf15ea037c0048afc81bf351c4678af501b203a458181d301de039422e80df094103be57e85430fce17841d1824715f503a647681d3047a2bcc03880e9047a0ba40e984c70992163408740e981d2002457e40e995c208143f48b2315f9037e102850481b3074c4678af501b2037c581823d0ad2131c2648b8500122bf2073c23d03a62b844f9820501c2037418640df91be233c57a87831a92351c03080df156219c206fc9bd15e5033655880cc81b735246a389c114bd03662c780db047e08f458188df01b1036e57e858f03a6351c6a488cf15ea1e144ea854300122df446a80db05fa27ca06dcb2315e626f44c4862d1322266457d80cf16060fe432184b70a16231458040d995621902067c54303a623ec28284c7170903362138640816b2bfc0fc823d119e007c1748a350b1a321c0c18773167603640c3831508a2168a057cb0315620162041c07115e501ae55b88cf15ea2bcc4de82bf029623f202cc64702e61f72026c1f91ade32ac0c98857036a28044678190802b35bc03540018002004400a8b030abe005c0e48afd063a2bda000c001005e2bdc18c8afc800302d4580804d15fe2a3c0e48bcd00022ac402c84b7098e0e042138af715fa150c18c8c3715f622640a84059816a2c040268aff151e2f3400b801517c6273c0db8c2d15ed01360268afd002e00540e4831d15ed01365798afd0392013429285090a862bda026c001016a2c0406684b7098e02b405780b9002200545b08afd019e01340e4877714b63c1c71e80e700b22a3c06d40598e462f3400b800115ee01645ef842680b32b2c04c8d6f1956301c14d8ab1124207246d783810b1e2a3406f86950942040c07e8cc100b2050442440599596072404c892101be1a5425080fd1982040c7488d831956301c0ab8daf067614a478b8ec51ade20dc69a819310ae01646558193119e02646d781b5180a040c1588695125501665558c490102394c19b88dd00b2006c04840599606038406e8af50392083404c80590a523c5c4b18f071ade32ac603829b1a420a2c45b8acb1b5e32d437480e51d8a020c2cd86f51a2603a457a831915ed03a671e82610101039e00080b5019a12dc26380ad015e02e457e8b01009a2ac40e487771242028c177849107021dac06d84330b0a1a5457b40df88960e2206dc0ad14b6033425b84c715620e0417781c9047e01f43d187a51539013655881c914b60bbc5e68475009a12441c0823f0f4a109c3d1807d11322bcc57b80db0a86265c43685db186e1a3c1fb855881b711d4051819f0871033e56582ef18da2bda026c525009a0f42066cacb03922f34072842f147a260416283dd156211b400b801106ce03942318875100102d62598928813f280460281ad0c4d025e006801513bd02463e08f170a520c4a041c0dd013201640708af5039208342948f1712c63c1c6558d21051635bc603829b1b5e1ba40728ec515e6330c6608b190e1a1c4c0ad8453098a1bdc280809f168a3a8c447407d85fa206416a407791d219e41bb407387ba20fc570407185fa1acc4f9406385d2018c482406d83a60c8c4f6406b9942006c1c7405b80da026411e82e901ca016c0358aff080a16042368c87014625641bf812100ee282a035c06d00d62d6457b406b80e201ac5808afd073a016c036823d05d203945798af70d8e074c5c5854300122bd45ab81c10abe26f41108097188a2b7c43f8c3700e604940968b4a80e72adc1d589d880e32bdc4458afc80d701b457e8af709620e7440286c680b72bcc02d870100da2bdc3638bba80b7016c57b8b010962222c57e405b95ee016c035839d15f901ae57f806d0d8e2bf40048af5031a150c4cd81d316b201ac03681ab0d8d01ae61b8afb0a6a2bcc5dd82090d862d3c06f83d280b7016c1ce8afc80b701b404c8a3502fe101457980e515ee074c5d486c70d322714176899d00b601b404c82e912b2028c236858115ee074c11e806b00da026411e866715e6039457b81d317521b1c34c8405138a0bb44ce8a3502fe268403984b7097a1d2c6838545186e01f2035cafb0f4e11c402685250682340c59c811900e1016e57a805b1342290403984b709621d2c03e405b80da039420289c50132028c11e82e9190e11b42c08b8b062a0c0c57d806b00da026457d848101ca10144e280a3047a0ba4643846d0b022e2c18a83030d8e0d1402d851507762ce406785a50152036c242836d086d01ae21e80db019a16942f4805b95f601b404c82e912b21604202823d01ca016c0248041042a01ac048855f0e8d016e04c80a308da0ba41e48b3900b601c203ec5bf0d0a0c1c090407380da039420289c505da08f41748815185a1c5c474898e80db2bdc57e823d01ce01b4207807301ea074c01783930be62bc4579815f137a01f460482d315ea0f7433c81290c7a020c0ae81948107074c578823d02be01b407a807d05a60f740b085f318122bd40948013001a055455b80e7081e01cc017839315e62bfc08d858108d20c2438e8307149a11fc10c887d038901f60e9823d00da103c07a8013001a039c017839303562bfc2c0846900fa1ea438e8a4d049203a2036c06d03a600bc1c985f315e22bcc0af8083080a117c57e84990a8604ac4d1815d01ed)))) (q (q (q (ReplayFast.packedGroup 6 0x2bcc616808b00fa2c0c4678af50f0635246a380610082002a045c25515fd01f60188acb00f3074c03c800f00d62f7457e407983a6233c57a87831a92351c030801f15f6002c1748079160201f4112801704721dbc16a8c2d011601f40e9800b002e1dbc61688cf15ea00c400582e90f0635246a3806115e608e45e68ab103a60b5417e8073012625741ff409380622f34122408b81160104581408b95fe265c2e4828d048901f60e9806b17ba2bf203cc1d300f2074c035846515f901e60058d4704721a2c0ff8ae080d7002c0098096806f2bfc1b284cc803f007c57a88cf15ed007e57b8037047a2c0c558823b04720dbc11f81d311a61e0c0058031003e2b2c5798c4f0c96163c03588af00f2011457b40798fd213cc05c8b0100f2314455f406b8016351c070803504061282022c54315f900de57b81d311a6002c174803101e2007c03e8af30cf201cc0228af71a8e002c01b802b01cd01165818ab1165500de0058af711a60ba400f827b050100b638b8b02803f00c45e68b03047a002c46a80b50059002e579800b11d203a457a801f11fa002c5568afd15ee074c0178031034200dc0ef8c31011500de0748af5003e23f443e800b155a00dc4a9806b1225007e01880e915ea002c6a38d490efe1e1455688e915862b1c67a8445127619bc579400b95fa03a457a8af703a634d468f819b0f06009c6b782c1026e22dc2f98c8d09da007c299800b005e2bc40188b0300b612647628f0702be179478b8af319560aa40a78349008a2b140f481e51b5e1c64049874b172e1d6c71f8e9102c9024e0748cab004e34d468f819b1606016c0188045158a36bc38c81e503d2077c6b782c1026e22dc0058af50552053c1a48af315ee074c01785e51e2e2bf424c8f071d8a17cc09480ef11a63234276801f0a66352434186690ec612944358b331d2238fc0b2404581d22bd40178afd07162bc40af80f515e626f44698783021a03a457a802f15fa0e2c5818af7006208f4578815f01ea2bcc4de88fb0a861fa46a38d490efe1e143c185f3008a2c0c2c08af3137a00bc578806900ca157c1b2852b01362ae4497867903fa177c49c4045808a1d2c0b0866f03fa111449e80fd1271011607b800511c203a457a802f15fa0e2c5818af700622bc40e9815f01ea2bcc4de85e50a861fa40778d471a921dfc3c28783008a2bdc0e98b030bca0e2c2a187e9143607ec2b380f914aa00ac2dd809306a60c42022cadf16161d141878bc11572037c07c852b132a1c14015804503a1043657f837311aa29c207ecab9068d03e60fd8567159a16e456a40f781d22bd457b81d3160600bc01885e515e2057c57e854301de351c6a4878511fa05840fe880b055a2b345e08ad10b4e159a07acaf711a61e0c017801f110221f447e811d045201a45ed40938126003458185810816023c29585df09a21932077c1d3096e17842a18afc81d3233c57b403180622bda069c23d160608fc558803a818b031420140af95122c0a03cc373071101ae6a480e91a8d00c601884b7156e01ac11f823d17da2c0a035c06b00f200c46a38af3156e02bc0e98d4900c202d41c1891117562df4038891c816b074c474834716062e0c25884c9098e02d2065c8e9160500c601889bd15e500c66a48d4700c2233c57a8783015e2bfc0358041160623a403c803103a61e144ea8af301a62ac433c8389046623f40ac80ca81a72bcc47481d30c5a263c4c980e5133e2ea41fc83fe81971acc17e82e901de1f745c4404183a608f42c0802d15e626f4038807318fe0ffa018c07900d6351c57d80f10062016c073802d14a2260a018c01f00d62bec07880af15fe11e403c81f901460ba458188e9006201e403588cf15ea1e0c6a48d4700c2034a018cb01034e162c28d834b00821d4426e89f707221524065858d006103c64de8af281a72c0c47489cf14862ab432380d307ba043457983ff073226d2069c2e903a60b7468e898280f301ac05788cf15ea35246a38061074603c457d8041160201e40738af3137a33cc13d847d025a2b9a03cc079096e02bc03583a301e2010458081d3119e2bd43c18d491a8e018458188e902ce2ac44fa88cd00b215945708a8b05fa2bcc1ee80db07fd01e603c854315f901e60788afb03a61782020caff15f611e40fc82e91a92351c113801f0c9e162c178851b069630ec02089f71612034c03c84490476150460d40f18746074c57e854309e62bf444b8899074601ac07888ed01ea23b407b84b70ac6236a07acb03047a016c5da80ce81e32bf42a1889711320e8c03580af1a92351c03080f101ea1fa207bc5430fd103d647484b701ea03dc067827a81ef23a425b88da81eb08f446d40f195fe074c581881d047a160420d84c9098e02d42b540ef85fa1acc16b408b9602273c5dc406b81de01ac0fc80af1ade34d418d8137116e13b400f8533119e347c0cd82c91d4623a45818aff11da07e440e84b11e0e00bc3248ec50be63a440e98af51ade32ac154814f06922bf42a1838b0a1203c4017861d15e22bcc4f88aff03f223a4581858111da3a4457a8cfb1ca61444614808d1c7e022c6d740f1911e0b94463811481df01ac02d88e9160503a64dc89c3094501ae57880d915e61a6c0e98afd0a8601aa06fcd49033a351a06cc02f07162bf2057c0af15e217cc462805b0df2) (ReplayFast.packedGroup 6 0xc4a00bc23d019d00460088017006d004e009809683cb0ba404c895882eb0d44013416582ea05940fa4117822e2c0a02cc17100b1078e5808b37160500f601e8262806b00d457a4063845e018a0efc0e50489071e1238b02838b08cc58141c1807a2f0a064c44d0191069e04c81a6837f00f41be41bd807a0cba046c027011906de01e881c836b026459741b1847a00f42b441ab807a20720d1c1a315f906861c78afc812b026404a40ab9ade02aa0cfc8b70dd212b20cec873175105d60ba8332832b34d40fc8bfe831b34d40fc8d6f0635026604c8026830f009c6b785d90535061629485f282eb161c01e854a82e713bc5814143807a050a066c0cd160505c65588b0282df00f41ac40ed807a03b20b5c03d05c9059e01e82ce82cb00f40fb4153807a054a0b0c03d0751057e3e28b0282bb23945814159807a15aa0a8c03d1185053e3ce8b0282971dac5814149807a1c1a099c357160504ae01e84ba824b295c5814121920e2c0a08ecba11605046e6288b028233314c581410f95c62c0a086c03d174503f601e8b5a81f32b6c58140f7807a14aa07ac6e7160503c63f18b0281df245458140e987c62c0a073c03d0499037e1dc8b0281b7101c58140d9884e2c0a062ca73160502d65328b0281631e8c58140938f4a2c0a044c9cf160502165638b0280d72b0c58140458ad200f6022806b007901f65798bb080d71e8455888e900d501c6579866d02921f5201ecaf703a608f45798045156219e447489bd00fa29e401e807300e22ba201ec07d14ea299c57989bd11d219e457b81d315e200bc2f9869b18ae324c0448afd0a860c6461b8af50cd21a0c39b808b0b5e18f41ee807d14ce17cc0178af701122bf418c8af514ea2bcc4748af1010a315c64981d30a8630dc3418737047a0b6c17c803d0d3626f433c8483163d022e43e81bc81132bdc03e81d315e623a457880850d3617cc5638ac3137a19e411e8531144e18f41ee8cb905b62bd417c803d09062c7a042caf315e21a6c2f9807d158e2b0c4de8679010a1ecc2988d44810b2bdc578899b15fe1604391807d14f22bcc34d85f3005e29d453388e90cf2074c57e85430ce60c641c585e1186e1a0c57a856318d21cc424384330abe151c10e8399040d01f669a8afd15e6016c0228af711d226f403e808515e232fc71f86f91d2236bc0fc8d6f1956301c14d89f1192a05046758cb5005e0c641968c491556347c374883701b2324c78386491e2e14a4762800b06aa0a2464c816d03c62d1419c85fd06b6331c0b7408580b608f4579807113062bf41d180ce80fb016c57b823d15e62c042f984b1185a01c45b84077818a10da035caf30d6601aa025cafb08f20bd4025406d818210c2022caf300fa2bc4017869b11d22ab44de8af703a601141638afc808b2bfc0368afd008a0e2c0a5406d80ee01f42f985291e2e08f402d8af705ee347c57889f100f235bc69a8c95001632ac19a8137033634ec57a85d9053622dc0a7830b010a36bc57e82c71d2204cc2db83490dea3a8c0ea8ec5005e19cc7838b130e3618741aa806d05f21a6c7298ca3071e06647538b45188202243808ad304d622fc793823103d502262f98af703a6150c017838b155a3b143a58af70a523c5c3f3821303d60f9c1f58d3900be3554187408595fa01f4578802f187208f457b82f715ea17cc3f3856315ee074c09485430ce61a6c4de8acb11d21c4461c802b0b02273c556823d0a1206c203ec2e9047a01b457b4077846a01dc174806d15ed01de03b8aff0dfa102c57e80b1005e0e2c25e853b1ae901e604c802680ef12f403b8c2d15ed01de579807715ee074c2f24077937a016c03b823d11b22bec4cb898b00e22bda03bcb8f15e101ae579806706010186030881105fa018411f89f315ed0186030805b155a2c0a030c9791302016c581864713b9005646e801480970a44025403585ea070c2ce81f080630224042820e803f08ec11c8aff0146074c23c836f16f222bc2c689c90069006e57d838b13f1002e57b801f15f6002c00d806100ee00c411f89f305fa2bcc03587a50f462a72035c00b00ee00c411f89f301ba0384035807880ef006c4678af500122bf2018c077003601e425b8031047a08e411d8b03179a2ac43258a8f1602119457e407780f2002c4f980e101ba01ac00580dd01c2006c03c84b70c52157c5588b01151e0e02035c55f1605018600d8079096e002c0188d4700b603944c0896f12ee2c0c5658aed113a074c558823f04720e942508381040a2a3c20a401b8016006c02d8b03156203944678af503a61e0c6a48d4700c200c44c0896f12ee2bcc5d483fe8037074c57f8079096e233c57a8783003e2bec00582e9013200c42768af30036303c5d4807d001600c4174801b03a62b2c38b806b047201dc3198afc80ef00c400582e90036303c55881d30e2e08f403c84b715961f741c088cf15ea1e0c6a384a1040a2b0c5798ba909e62c0454480db00ed01f6581823d146a321c258828102fe19dc58088130e9a29043368c148037007c71e8d35001602646b782c9063632ac0c988b70de6233c68f8cff1d8a3a4403c8af50f060ba401884ed01c203743148b610abe2c047838f17160632345658b6d1b5e360c65a8c9d10ae20dc6028aab1892020400d83131ca6237203cc01f15f601e403e8b0300b6)) (q (ReplayFast.packedGroup 6 0x22ac362407195e600140078af718de19e455b8147171101b60118af7001e00840178cf500662f6c1f6406795fa2bdc033801515fa34340198af700b6003c2a181d3000a002457f8581014606d41748af317521dcc09d8c6f0cf2308c0a385fb156e15ea033c02f06322bd40338af280672bdc007823d010600ca00ac095004200746598279004600247488aff001e00347838195031a34d402d80791ade3b142998af30d6620fc33c806d00e22bd468f8afd1ca617ec0318e3d06761a8c7518115162604dc0cd88b7196a30a467d888f168a033c2fe815102ca360c1098015064d01c60368af30cf2003c41f8af70d662bf42fd806315f6150c03c82f500122bfc53081c3014626f42c0800d012a2adc62e807111da102c1b2863317a6087461b8c6f165612dc2b08b1d0e8207a43ed407195e619e4007883f15ee1acc57e85fb0a8601b40048aff0b0201c41d180bd151a03046b6407180da2bcc33c805b001e20fc3598afd0bf6018c57d800915fe01e405185811526025462e8ab7137a008c01081951c7a0cec3518e5305ea298400e853304f23a440068f07031a35bc7628503027623ac07d81fd03d6360c082821d02c23a8c08a8b1303de2d144478cfb185232d445b86b5053a01c464e40ed95ee150c0048aff08162f4a038c771030101b65798af7005e019c57a831915f9019e007809519e62adc0178679107e26f435980210046002457f858115ee2bf42a18363071617ec6aa8299073224d40dd80c1040e23b411e821d04062aa2031cafd00122bfc05180210046160457b8479068a0e2c0368bda802f002457f858106ca03f2004cafd001e005c0318afb15e61acc4de8c6f069a20fc55b812300ce03b40318e3d1ca6016c03c8d6f031a003c57b8009053a22dc69a8d21195633fc57a88cf1a76174461481950de6231c04a8af311aa005c4de81ff0a522fec2a183a30a123c5c01782f50c2a3b14014813501ba07840d6827904b2237474781cd1d4605ba033c06700e103b60078af3137a01a423e40dd80f20bd457b823500521a7c3944063801e2bdc004831915e9005e0078af700b6002457a8af304aa0c6457d400f95ee08f40078afb005e074c4f9801301c2157c6168017132e04fa00bc017001e00bc57b8063001e2bec57b802f03a6004c11e89f301c2157c616899711aa077a031c0dd15fd005e0078afb00b62bdc01781d3002601e411e89f301c2157c61680171ade24146c1885715c20f7417e8cab15e62bf40ca8daf1c7a0cec0c688b7196a20dc005800d1e0e34d404a8ec515fe3a440f2812b035607047518ab911da29844de867902aa06943f08af51a3e0ffc47b8c9719fe018c089824b0c1e394c0f88aab0a2218440ea816d01d904fe46a81de81db28fc58980ec802f34d40c98caa801f2bdc0078afd0716005a007cdaf00b601e46b7818d1a6a325409b88b7196a2bdc0078aff15fa150c0cf8e530c2a2bc4747800b001a3c1c04a8ec515e632ac30589f105660f5432485111a3e14041aa816b034205b2007c00b1b5e0034783818d1a6a2bdc02d80791ade3b1457e861d0a86003c5788c95030a04dc45b86e9196a0f543248d1f1e2e066c5798cab056627c437a83550422394c6518ea302cd010e2c0823d073224d40dd88ed037a03f450c821d0755003e57e838b15ee074c2c0823d014612040da838d13e6004c5708af301ee0bf407e83dd062a2ae447682a31756244444089270bf61232006caf7001a00bc3398afc801b003409f8aff047a07da006cafd15ee150c25881d7001e00345e9403f807e010c017413f95ee04fc017867315f904fe5798afd09622bdc0df8af700b6002457a81ed027e25ac57d41bf847a19cc0df8c2d13e62bec476899703bd07be25881ee83333a8c0cc4203813603f20fbc2e90962080a0d7c1af02e9018e03c8d6f0566066c699806303ed080e03c80a3189604320fdcafd1ca607ea0e5c02b1b5d04fe03c84b1027e072a0f7c4bd019d01460288094833306640f7888e80a333cc02841ff8f9222120e5c1cb03fb0e6c00041fb95f638fc67e41d58c2e07520fbccab1b06215c04f41f58fbe185a01acaf50e5200d20eec62b06560d740b24095812a07745808afd0ce62bda0eec1dd15fe07d4580857d0be62bec4cb81f7047a12c40d888ed15ee07e61408c2d03bd07de0ee8aff15fa002457b41dd960212c42be81dd036103b638d80ec83bb08f42058b01096217cc03c80a303ea312c08681dd15fa2c04258831d15ed07d617485f2802b35bc42b8325002906b669a819315ea34840fa4141980e0a6c45b86b5035a05020f9cd831ade06440f941f595ee34d4467834283e732ac579860f035a1d4a0f8cd6f05660052038c071043107360e681ae834f3a8c0d341eb840e2c745e5415b82b62eea0f3cf07168a0ce406740fb846a23541a380fb15fd033e78b8b011e0e14a406741cd846a2cb43e08e8f04f2006467441b98f8206620d3c1b903ce185458b41759d223a8c0ea415385d2069a061c0c315ed037611e82e905022bcc33c89bd05fa038406e8175190e3c5c0de8153156e102447682bf1756073450980730fa226bc0a341e99692096c2118146828733bc00586d680ef1604051807681db2d140a140979626025a067c71b019d025e38d8096819f0b440b2409785c6059201bccfb01da) (ReplayFast.packedGroup 6 0x37406a805d051e038c27f852f00620072011c05b002a23b4017807915f6001455b82bf195e000c6b787e1192e05f465540219b06215c0c98caa803b062c0c14015805e002457f807901462bec0018d35012a35bc00e8a41002a03fc08386050042002457f807901461604007823502b209b41538c8716920be450f40219b06215c09b4015802a26f4579401595f60054001807900122bfc2c0800f1a6a2bdc6b78cab08fa064c03488571b0608d4073827d04ee03f40eb8a6905850076001807900122bfc2c08d6f15ea0a7442b8d83046a05640988b488033003c3598af2802b003c110805080070254007801519e62adc001800500b601e40048aff0b023a440068f07032a063469a8af71ade3b147518af3195631bc359883f137a19e41cc81930c2622dc0348bad06920064010802500562bcc1cc8679137a003c41f8095002a33cc08f8023024e2b9c00e4023812a005439b8a270e82003c03c800915fe16040128ab715e6031c0ac80210292011425b8a1d0a8a008c3a0800f15e61acc4de8679107e184c0348ab7002a1dec0bd818904fa09dc10540238d121fb457e83990cf220fc3598bbb004606cc21484db15e223ac0518c870ee22d2417c86d08047025439b800f15922b1403c800915fe160457b86890fda0c5c51c8022805709ec31a88eb15ce1dc410e8127195203f407b8afd1ca6231c0a4809b0a86045458980cf168a223c0fd85111482301461181d30ffe09a40a2820f05722e2436082aa804b003c00c8af30732025400a8cf3156e01e40048aff0b022bdc476840b0706005c2c88afd023e1cdc3a08129018e00943f6817b003a008a012c741012a289c00a8737001e2bcc35989bd0cf220fc3098069156e1a240c4877b0051008e34083191692028c017401d801e2bcc35989bd0cf220fc3098c6f1776002403c8127040e2c7418887f50c4a1afc00e40218032016c0078af30d6626f433c883f0c2601a41cc8c6f1776025400a8cf3156e00140048aff15ee01e401088ed08162c441c18017070a0adc355859115fa0e8c096811f045a1d044408afb1aaa081c58e831113b22f6c1f580c90fea151c312828f04ea034400e4021801e2bcc41f86b3047a00644de867918de2adc002800915fe160457b80950042028c050809b15e200bc2c8899d15fa00ac184874b071603f4021805710fa1a42010c00f00122bfc2c08af3107e0054359823d02b226f433c861300d20e6404a8cf3156e2bdc010809500122bfc02d800f002a2bcc35989bd0cf220fc3098309037a00ac57b81d30b0208f40ac8c6f000a003410e812d01fa04ec57e808f0e4604a413f84370866035c0378307016611fc05b80bb00aa0f6c2d6844f01e6168a010cae7040e2c7415d807d15fa0c2c585401d893e198200cc00915fe131c20481b6802f008c57b4015802a2bdc57e831915e9005657a8e3d005e005400c8af500f200bc0048aff14c22bf457b81c3097a005c20d40198032001403c800915fe160411a809c80330034783805b1d8a00240ca80791ade063414e88b700062eb41a488c71d2234846c1801d189205d458980211ca6000c03c8d6f031a0a7445b8bad1852348469a8d83004a006446e402580123a44596819880432d14067401d800634d403c8d6f0033050c67f8caa802f002457f8d590742043200ac00d1e0e016c7628009032a01e46b7818d053a22dc0018bad0692231c7298e3d18523a4400c8cfb02ea2c4c57e8af5053e360c0178af703862bfc5308d210b0234d46558cff02862374650816d168a07bc07681b0800700140048aff001e2bdc6cc829713f62e6c00b815b003a0054001401d95ea00d40e182ff008e145c1298afd0a8601fc2d883f501520d1c13d4003800623ac14b800f04f5000e00782970006239c13d4003812a003c67980050652005c5cd8003052e002457f8af7040e0874012887d156e002457f80a3081600740108938804b157c02040238a862bf2010c00915fe16044aa81a9155210dc39183fc803b19e45794017801e2bdc0028b9b005e08f40158afd0a86009400b800f005e33d40158005065221f455b8b9b00060a5c0048aff0b02007200bcca7002d00560028b9b15ee025400a802f0e92074c0948afc803b102c04d808f0cfa2aa200ac52716de00145cd89fb00122bfc57b8095006a290457d84790092154457e400595ee016c007801503a6025400e8cb304f20014011807900122bfc2c08e91001a3c1c0ca818d1a6a35bc7628533039600cc729806711da3a8c01080a3036a0ba45798cab18de051c5d48773137a19e40c988f71b0617ec45b885700c62eb457d8e3d0692231c614862d022a33ec611888f0d9a1f54508803c8043002457f8ea300b62bf4011801d0a66014c391800b004201e4748800d1e0e06540c68d35012a35bc7628af1005e268409b834506c60e2c71f88b7079e01b43798af51a3e0d84351819b022a02ac0fd888f02d5019e57e80530e46002457f8067005e0d141c58b69018201b2033c0530e46002403b8afe80a72bdc007801503a6002457f85811a1a019c02980a3036a2cec038800f00c633d4034847c80e32bec1a6807080a7019c1d1801515fa343455b806d1102030402988ed17562bca029c02f15e200cc0048aff0b02003c57b81b7098e132455480a5013604441c38af500a6))) (q (q (ReplayFast.packedGroup 6 0x1ac43568023047e00cc00280171b5e02646b78d8319562bcc34d8c97028232d457b8d35009a0bf40ce81d312ce25ec11d8239047e2bf4729831d08ca18cc2a18d1316023c1c0418081186e163c00f8afb1c7a2374023820103a2013c331886313761d0c0134047800a3a4403080171b5e02646b78d8319562bcc34d8c97028232d4603815706922bdc02686f505fa3b1409e80471e2e01dc0c8806e803f001411d823915ee007c05c8bce80970184579806b1132012a037c061002e36bc7628285191a183c03740859ca62bf404c8d6f1956301c14d8d8310ae33ac0fa408383a613cc03a8b008103008c03883a7001901d60118071005d01860028af301ca06740118071002e01844de807d047e27cc57b40578472076c0c7405180320054012886100a1012e00780230096042c03a404795fe008c03881c90596011c000803a80833a8c0d381b9012d005e57b8af3000a005c038805715f61acc41f8023008226f45ac807c80af005c02b8b010a5a2bf42a181d30a150016579800480ff000c06d40798006045a03bc003012100e6001803880eb000c066405980060162038c00302e101be001808080db000c0a6406b8006071a01dc0030075019e001862f1605018e00189cf1605017e001815e80bb000c0ae405b8006053a02bc0030f3d0156001814a80a7000c099405180060492025c0030e4901260018120808f000c08e40458006046a021c00302310106001810e807b000c466403780061bba016c003005900d600180f88067000c21f4031800603d2017c003124900ae00180f08053000c07440278006037a012c00301b1008e00180ca8043000c062401d800602d200cc0030161005e00183d8802b000c049401180060222007c00316a50036001864a8013000c0424007800601aa002c02f000a0e2c57e4005800600141ee8afd15ee150c2f989f503a600bc5788015000e00440438363045200344cd831915ea0b6c00482f901d5003600185f313ea2bf4003800f1e0e36bc7298d35000a0f746558af113e2023400a8019030e009c6b78c95026e067c45b8cb51a2600bc30e87c1035e2c2c0088af70a86074c0058e91194205b419c83190fce142468f84eb076e0d540678cc7014d001e00185f313ea36bc57e8e531a6a00141ee8cab15e227c4046801500322bdc0e9802f000e30c47834007800617cc578869b137a01a451d800d16a627d46d78187004e35bc69a8137033e394c45b8cb513e20234748851102ea2bdc57e805f0e02327426280151956150c017861d030a32840b68339002e001c0018e910be627d46d78187004e35bc69a8137033e2bdc57e87e7025e3b147518250800f360c00380a70db617f40b282130c560d3c75186d88033002c57889f1004e35bc64a8ca30ba60c7c68f40079ca6002c57889f1004e35bc0178c95000e304c68f4017800636bc0c380271ade34d409b819f02ea00bc57e861d1d2232840b68339030a3c5c1118d191d463a9a00ac0030be627d46d78af113e2023465580271ade061c64a8d35026e22dc65a819f15ee074c0178afd0c3a394c00589bd0d3608fc117823b04722d1c18c86e11b063a4468f87531e0e14440d08ca302ea05b419c801500d2017c0328a3b041a1c040678c9d000e029a00ac0030be627d46d78af113e202347298d351956009c64a822f15ee2bf401783190ea6328c3708f07047e02fc2c78b471d22074c2a18509000a0f74250823904762f746b78187026e22dc65a8d13033e1874008846b010e0f941d683b1012233c4671400595e21a6c33c89bd0c7a2bdc57e802f06321b840028af48023000c57e8af70a8626f40658d5501dd003e57b81d3186200ba002c00315e21a6c33c85fb01963c1c00880030be600345a98e91015e2bc438086ff0e961c143818af70d362bf433c85fb13ea36bc0138d6f030e34d409b88b7196a067c2a181d3005e1874729800501120dec0c280b5063205cc61b8d1f03360c94689800f04321d0439b80f10ef208bc061888710e23c5c50c821f110238fc1eb88dd08b63b1401b4011838a000c2f9800d16a627d46d78187004e35bc69a8137033e22dc65a8e91137a032c578810901120dec323809315ae07ec7298e3f15fe00bc34d87110e021bfc3a58afd15ee187400288f7043230143a088dd1942000c1168f0715fa150c0e985f301120dec3f38c3708fe0c1c008888109d22862008c0030be62d4c748858f15fa150c01783d717b62c6c03a84591d463b14128400f8006032c0e2400d80062bc438085f30dfe1d2c57e8af70a86074c4de80cb011200bc18c86e1186e2bd4334808b03c50016655800515e5002600181d30be600bc5a98afd18620baa002c0271ade325457889f102f9000e03c8d6f00062bcc655800f00122bfc03c80031ade34d4655819310ae360c11a800515fa00341c585810096347c67f800b1a75003e5788c9513e205f2006caf300f2000c6b7800d15e232544f8817d195500360048aff00f2000c6b7800d10ae360c11a8581014600540028009002226f457f800f15ee23b420580170b220e5c5bb83b7056e13d46aa401582b204c40da400d9a6a04da002c00300f234d46b7802115e601e411a800f00122bfc00a840b15ee10242c888ed002e00bc00c80050b02003441f8679056e2bf42fd802900460e8c47d85091aaa) (ReplayFast.packedGroup 5 0x8345b082250472065c2f38c2d00ae01cc0bf8e3d11ba06bc007800515e60ba404c80710cf200ac0b48021003a000c09c8b02801f349c01a8e91001e21b44cb8029108a0ff44e380210b3e00c2017ce5300c2005c6d780991ade32ac603829b004a004457e80151a3e0a2c6758cb50066344c0cf8009000e3b1401d800500e2008c5798bab110226f433c8af715fa150c00881d3004e0ba41c585e10a120edc14c80690bf62b7c0398055005e007a01dce3d11ba06bc0cc81e6806700940088afd002a012200cc06115e6008c0388997005e2f7c0284015800a005c57b81d3002600fc0fe81d904010046002858f002e2bdc0e9802500260024003802715e6008c0388afd006600441068239032e01cc0bf8679137a01f4595802102d21aba008c0051ca62bf404c85890b0a163c0308af7002e36bc7628af300460ba40388d830022003411f8019002a015463a842d062a0fec01d8e91009605d40f387e102da325c6508d35009a23746518e3d063207ca025ce5315fa2bdc00b8daf013235bc6558c070536360c0ab86f7033e0cec1458e3d0632347a01dc02700c22a745794035800a01847628b13002e36bc5798023013232840b68b4503ba28fc3f08c85192e34d40f94033800a2bdc2a181d3002e03841d087dd010100960308027006a2bca004c00500b6002457b81d3002e004c2328afc8013013c0024007800a016c57b81d3002e2bf40038013009e1192003cafd0076012401f80050076012c64b802505062bf457b81d3002e36bc6558c070046002c038831903fa38f445689df044a014c008800d002a017457980610046009c4d0842d131626dc0088025000e002465580991ade360c43688f900be3484019405d9d22021469a87d8809f054c01c4049802e36bc65580991ade002c68f828b056634d467f403b8096325c0128afd007600fc0028e5315fa2bdc0e980171b5e02646b78cab180e0a6c005831903fa38f44ef803900d630a465a88b71a6a1f6201dc04b192e01847298099004e005c6d78d6f1956301c14d8af315ea347c1458ceb196a1444748805d00922a72012c0611342009c01180710076019c03f8024809700147298afd002e36bc6558af3013235bc6c18141196a013c68985111d1e3a44025806f007e01aa037c005002e36bc04c8d6f1b0632ac5798141196a394c0278d13034634d40f9406b800a2bdc0e9801701320ba4490831903fa38f44568d4d11ba31d418a81790f81013e0028af7002e36bc6c18d35009900fe0028af701c200fc0e74047800a005c6d78cab15e602646b78d8302c6027a019c5ff00f1009e0028af7002e0bf4174828115e6)) (q (ReplayFast.packedGroup 4 0xba40098bf91602018c069803d006e01642c780450086001c002800315f62bfc23c8af703a62de405c85e0800f163403d85e0800300140018afb15ee074c00b802300e2004c0038b0100c60024000823f00ea00342c78afd003e2f72000c005000638fc57d88f500c2005c6d780991ade32ac603829b15ee074c009800906de2e140008d1f051633ac65a8837000e2c0409e85291e2e0ba40168f071d8a2bf4729861d17ba30a4056800b000a360c04c8d6f19560a2c42b8003002e36bc0238c05192e040c4fd8b6f0202006c19f400b91ba0102004c00515ee074c0018afb000e2c047838e3f002e026417482390bce00e463a8ae101460c54007807b04b616142c483fb15fa012c18c8d1f002e36bc04c8d6f1956301c14d828b19d632d42948f17001600241598d3519fd003e57b800315f6074c2f0854315f9002672980611d8a01b2003c00315f62bdc3708afc80072bf40028af700062c040e980170132008c174801308ca08e40bb84b516fe2bfc4cb81f88007001c0028af7004e005c579802300e22bf4017800301c20e8403289e50fba067427182ed00f9001e00c8afe800700140178e53002e36bc04c8d6f1956301c14d802500222bf400a8d1f051633ac65a80331a26067c57a8a4115ee074c00980091e0e001c0138af30046) (ReplayFast.packedGroup 1 0x28001002e08bc4828af6800300140018afb15fa0e2c57b838d0a8600040e980170046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48008804000008040000000000004000800004000000820000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48008804000008040000000000004000800004000000820000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48008804000008040000000000004000800004000000820000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 59, 86, 107, 122, 174, 183, 206, 215, 219, 231, 234] 0x48008804000008040000000000004000800004000000820000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
