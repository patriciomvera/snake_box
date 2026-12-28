import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ea1d439865) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xf61cc35863)) (.fork (leaf 0x1762dc598a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f63d479873)) (.fork (leaf 0x14227c4d88f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12589a)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d239c728a9)) (.fork (leaf 0x19a2b44688b) (leaf 0x126645274))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbcd722e2)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x5702e)) (.fork (leaf 0x15e2b45582b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xf45e1258)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1f61ec3585b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xe65c5388)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcbd9031e)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x1308b0)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 19 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 15 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021e42c839) (leaf 0x11161b434))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1de39c578a7)) (.fork (leaf 0x1722dc53897) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c22844f899) (leaf 0x145e84286))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe05b9370)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1a224447889) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc4581300)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x12620c09803)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xfbdf025c)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x13224444809) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11a804)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f63cc758db)) (.fork (leaf 0x1ce2bc53827) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xecdd2254)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22644b889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x123816)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822c456831) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x106e06262)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 13 6 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 5 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 17 3 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 24 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023846c8a1)) (.fork (leaf 0xee1cc33837) (leaf 0x134838))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xdd5b324a)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15e27c4788b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc0d7a2f2)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x79072)) (.fork (leaf 0x1762bc5588b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xf85e925a)) (leaf 0x1ee35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3cc738e3)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14d693524))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x1298a2)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x122814)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc54831) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x103e00260)) (leaf 0x1be36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 12 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 20 5 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 23 7 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e639c718c3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x114621440))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15629c51883) (leaf 0x148689510))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xe3dc024e)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f63ac658ab)) (.fork (leaf 0x12e25449883) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xc7d8830e)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xba1340e80d)) (.fork (leaf 0x1de2c45782f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xfedf625e)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19623445883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xb7d68236)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1d22a452889) (leaf 0x148860))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xf05d9256)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1de3ac7386f)) (.fork (leaf 0x17627c4d88b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x124818)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xda1ac2684b)) (.fork (leaf 0x16e2d459833) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x109e0c416)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 14 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 22 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 18 3 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1be35c4f85f)) (.fork (leaf 0xf21dc39867) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722d4598a5) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63cc59873)) (.fork (leaf 0x17e27c4d897) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xdc5b124a)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x10f18d) (leaf 0x128649276))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11d88a)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x6704e)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x12d82a)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x104a07) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1d239c728e3)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16a2b452825) (leaf 0x14c691520))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xe75c738c)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13e2644b893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xcdd94242)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x14227c1081f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x102dfe260)) (leaf 0x1f63746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 12 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 15 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 23 5 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1de3ac578ab)) (.fork (leaf 0x16e29c4b837) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c48821) (leaf 0x144858))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe2dbe24e)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1de3ac6586b)) (.fork (leaf 0x16228448889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xc658523e)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1322240c809)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0xfcdf23e2)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1de39c53867)) (.fork (leaf 0x19226444809) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb5d64234)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1722a453889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xee5d53a8)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1b22844c889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd55a3246)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xba15426845)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x108e0a264)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 14 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 6 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 21 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 17 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 10 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e639c728e3)) (.fork (leaf 0x104177) (leaf 0x110619430))) (.fork (.fork (leaf 0xca13422843) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xdf5b724c)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x11018f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc2d7e23c)) (leaf 0x37c3f8600bf1742d85703e))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x640a813024043084)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x12e8ac)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee39c718a7)) (.fork (leaf 0x18622c41803) (leaf 0x138840))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb1d5c2b6)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xeadce252)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x140850))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xd1d9c244)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c4568a9) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x105603262)) (leaf 0x1f636c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 13 4 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 5 3 (by decide))⟩,(low h 95 [96, 93, 91, 87, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 16 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 9 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf61cc3583b) (leaf 0x115623444))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14968b514))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x128820)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1a626c49883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc9d8c240)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xba1540e815)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14c868))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xffdf825e)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1962ac45883) (leaf 0x124e42274))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xb9d6c236)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xf25dd256)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023c4748b1)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xd8daa248)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xf61cc2d853)) (.fork (leaf 0x1762d459833) (leaf 0x151872))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x10ae0e41a)) (leaf 0x10e1dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 22 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 18 7 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 11 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 25 7 (by decide))⟩,(bitC h 45 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1d432855) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023e440879)) (.fork (leaf 0x1e62dc598a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1be2844f88f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xdbdb024a)) (leaf 0x1a23346588d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x19a2b44680d) (leaf 0x13b846))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xbdd742e6)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x5b036)) (.fork (leaf 0x1d62b4558a3) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xf55e3258)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1822e45a899) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xe6dc638a)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x121892)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822c4578ad) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x1025fd260)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 12 4 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 19 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 15 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1622bc568ab)) (.fork (leaf 0x1ee2e45b837) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1822844f891) (leaf 0x146685286))) (.fork (.fork (leaf 0xd619431843) (leaf 0x12781e)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f63bc758cb)) (.fork (leaf 0x16224446889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11f80e)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x18620c21803)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14b866))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xfc5f13e0)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de39c638a7)) (.fork (leaf 0x19224444809) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb4d62234)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15229c52889) (leaf 0x1478de))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xeddd4254)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1da3945686d)) (.fork (leaf 0x1b22644a889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd45a1246)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1622b448831) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x132834)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(prev h 21 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 10 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1dc33837) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x143856))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12689c)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x15e27c4780f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x11e80c)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xf95eb25a)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d239c63867)) (.fork (leaf 0x12622c41803) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb0d5a2b2)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1468dc))) (.fork (.fork (leaf 0xea19422825) (leaf 0xe9dcc252)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13866927e))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xd0d9a244)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1e22c457891) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x131832)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 20 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 16 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 9 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1da394668c5)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3545a875)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe45c124e)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1a625449883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x120810)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xff5f725e)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19623c45883) (leaf 0x13a844))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xb8d6a236)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x5)) (.fork (leaf 0x1d22c454889) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xf15db256)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xd7da8248)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xba16c2a853)) (.fork (leaf 0x1762d459893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10a60d418)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 14 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 22 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 5 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 11 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 25 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023846e8d9)) (.fork (leaf 0xf21dc33837) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16a2cc52895) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13e25c4781f) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xdcdb224a)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d239c64869)) (.fork (leaf 0x15e2444788b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbfd782ee)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x6b056)) (.fork (leaf 0x1762bc558a3) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xf75e725a)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1378be))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3cc728e3)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xe7dc838e)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16e27c4c897) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xced96242)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x15a29416825)) (.fork (leaf 0x1822c4578a9) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x1035ff260)) (leaf 0x1f63746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 12 6 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 4 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 20 3 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 15 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 8 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 23 6 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d639c718a3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1c22844f821) (leaf 0x147e88288))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe35bf24e)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1a22c448889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xc758723e)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x19222424809)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x12f8ae)) (leaf 0x1c23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ce31c53867)) (.fork (leaf 0x11e23445883) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb6d66234)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x110a1f)) (.fork (leaf 0x1622a452889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x12b826)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17627c4d893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xd5da4346)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xea1942a845)) (.fork (leaf 0x16e2d459893) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10960b414)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 14 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 6 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 1 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 10 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021e43b839) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x145683286))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xdfdb824c)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1f63b47586b)) (.fork (leaf 0x14224447889) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc357f2fc)) (leaf 0x1101bf))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622b45582d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xfb5ef25c)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ce38c638a7)) (.fork (leaf 0x18624c41803) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb2d5e2ba)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12a824)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1422644b889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xd259d338)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622b454831) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x105e04406)) (leaf 0x1b632c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 13 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 5 4 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 21 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 9 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(prev h 24 4 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xe5dc4250)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16a2644a893) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xcad8e240)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x1005f93f0)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15a2444688b) (leaf 0x125643484))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbbd702de)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x4e01c)) (.fork (leaf 0x1762bc568ab) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x12c8a8)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xd9dac248)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xea1cc32863)) (.fork (leaf 0x16a2cc51833) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x1338b6)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 15 3 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(prev h 22 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 11 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf21d432855) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023c440871)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1be2844f89b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xdb5af24a)) (leaf 0x1a2334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d239c72869)) (.fork (leaf 0x19a2b44888d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbd5732e4)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x5a034)) (.fork (leaf 0x1762b4558a3) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xf4de2258)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1f61ec3583b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1722dc5a839) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xe6dc6250)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16a25449815) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x121812)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1622bc568a9) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x101dfc260)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 12 3 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 19 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 15 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d6394718a3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4c821) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe0dba24c)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1de3ac7186b)) (.fork (leaf 0x14224446889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc4d82302)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xfbdf03de)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee3bc73867)) (.fork (leaf 0x15224444809) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb4561234)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14785e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xed5d3254)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1da3946686d)) (.fork (leaf 0x1722644a889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x123896)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e22c456891) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x107607262)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 13 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 5 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(prev h 21 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x202384688a1)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1348b8))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1be35c4f897)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xdd5b3364)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13e23c4580f) (leaf 0x13c848))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc157b2f4)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2102202402803004)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xf8dea25a)) (leaf 0x1ee37c6b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d239c638a7)) (.fork (leaf 0x20220438841) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f63cc758e3)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fa3ec758db)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14685c))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xe95cb252)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16e27c4b893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x122894)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x620bc1682b)) (.fork (leaf 0x1822c457891) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xee1d439863) (leaf 0x103e003fe)) (leaf 0x1f637c6d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 12 7 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 4 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 20 6 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 16 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(prev h 23 7 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e639c718a3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ba354668c5)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1c629c51883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe3dc037e)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x13625449883) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xc8589310)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xda1341680d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0xfedf63ea)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x15623c45883) (leaf 0x12363f272))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb8569236)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722c454889) (leaf 0x1488e0))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xf0dda256)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x124898)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762d4598a3) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10a60d264)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 14 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 6 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(prev h 22 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 18 4 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 25 6 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023846f8d9)) (.fork (leaf 0xf21dc39837) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3345688d)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1be27c4d81f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdc5b1360)) (leaf 0x1ba3346588d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f23a473869)) (.fork (leaf 0x13e2444788b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbf57723a)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x6a054)) (.fork (leaf 0x1d62b45588b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x12d8aa)) (leaf 0x1ee3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1021f43d875) (leaf 0x13783e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1da3ac728e3)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ca2d452825) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xe7dc8250)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16e2644b893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xce595242)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xda19416825)) (.fork (leaf 0x1622bc56831) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x102dfe3fa)) (leaf 0x1ba36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 12 5 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 15 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(prev h 23 5 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d639c718c3)) (.fork (leaf 0xfa1ec3583b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1822844f821) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe2dbe37a)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1a228448889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb215429845) (leaf 0xc6d8623e)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x15222414809)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x160eba572))) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x12f82e)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ee39c53867)) (.fork (leaf 0x1922a444809) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb6565234)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x10ea1b)) (.fork (leaf 0x1d22a453889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xeedd63aa)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e23bc758af)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd5da4246)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xda19426845)) (.fork (leaf 0x16e2d4598a3) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10960b264)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 14 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 6 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 17 7 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 10 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021e43b859) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da394568a5)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x144e82502))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdf5b736c)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f63b4758cb)) (.fork (leaf 0x12223c46889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc357f23c)) (leaf 0x10d1bf))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xfadee25c)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee39c71867)) (.fork (leaf 0x14624c41803) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb255d2b8)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xeb5cf252)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xd1d9c336)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14e86c))) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x105e04262)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 13 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 5 4 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 21 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 16 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 9 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(inc h 24 4 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13683c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xd219431845) (leaf 0x1288a0)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xca58d240)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xffdf83ee)) (leaf 0x1c23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x125643274))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xba56d236)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x87)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x12c828)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd95ab248)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x20238440861)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1518f2))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x133836)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 7 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 22 6 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 11 6 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ea1d432855) (leaf 0x10d613424))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62dc59893) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdbdb035e)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e23a473869)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11d80a)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x6604c)) (.fork (leaf 0x1762b45588b) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xf5de4258)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d239c718c7)) (.fork (leaf 0x102a03) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f63cc6d8d3)) (.fork (leaf 0x1822e45a839) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xe75c7250)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xcd593242)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xf616c1d81b)) (.fork (leaf 0x1622bc56891) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x1025fd3f8)) (leaf 0x1be3746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 12 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(filled h 37 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 19 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 15 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 23 4 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17e2dc59837) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1c22844f891) (leaf 0x146685508))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe25bd24e)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1a224446889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11f88e)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x12222408809)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1606b9296))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0xfcdf225c)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1de39c63867)) (.fork (leaf 0x15226444809) (leaf 0x139842))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb5563234)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1622a453889) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xee5d5254)) (leaf 0x1ea354698c5)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1722844c889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd4da2246)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x20230440841)) (.fork (leaf 0x1e22c456831) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x1328b4)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 14 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 21 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 17 6 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 10 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d639c728e3)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x110619268))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x144681286))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xdedb624c)) (leaf 0x1da3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f63bc768eb)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11e88c)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2402803004003004)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x12e82c)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d239c53867)) (.fork (leaf 0x14622c41803) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xb155b2b4)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xea5cd252)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xd159b244)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622bc48831) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x1318b2)) (leaf 0x1f636c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 13 3 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 16 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 9 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf61cc3585b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xe45c1380)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1d632c5586b)) (.fork (leaf 0x16626c49883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x120890)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xde13c1780f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1da1f43684d) (leaf 0xff5f73ec)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19626c45883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xb956b236)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x85)) (.fork (leaf 0x1d22e454889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xf1ddc256)) (leaf 0x1ba3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023c4778b1)) (.fork (leaf 0x17627c4d81b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xd85a9248)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x10ae0e264)) (leaf 0x3b83806e8da1a83304e05c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 14 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 118] (by decide)),(prev h 22 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 18 6 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 11 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 25 7 (by decide))⟩,(low h 110 [109, 112, 106, 102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023846c8d1)) (.fork (leaf 0xfe1dc39837) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xdcdb2362)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d239c54869)) (.fork (leaf 0x15e27c4888f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc05792f0)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x72064)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14a864))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf7de825a)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de3a473867)) (.fork (leaf 0x1021fc3d85f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1de3ac738e3)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd219422825) (leaf 0x129822)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xcf597242)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1021c428831) (leaf 0x1035ff3fc)) (leaf 0x1be36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 12 6 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 4 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 20 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 8 7 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 56 [64, 40, 24] (by decide)),(prev h 23 6 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d639c71863)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14e29451883) (leaf 0x148689288))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe35bf37c)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1d638c6586b)) (.fork (leaf 0x340580a012223846010) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xc758730c)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622bc4782f) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xfe5f525e)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13623445883) (leaf 0x12263d272))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x11b806)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722a452889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x12b8a6)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de3ac738af)) (.fork (leaf 0x1b627c4d893) (leaf 0x141852))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xd65a5348)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xa213c2684b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x150870))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x109e0c264)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 14 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 6 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 22 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 10 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1021e43a859) (leaf 0x11161b268))) (.fork (.fork (leaf 0xca13424845) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822844f899) (leaf 0x145683504))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe05b924c)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16224447889) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xc3d802fe)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x11620c05803)) (.fork (leaf 0x1da2c45688d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xfb5ef3dc)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ce38c63867)) (.fork (leaf 0x18628c41803) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb355f2bc)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15069928c))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x12a8a4)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1722644b889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd2d9e33a)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822c456891) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x106605262)) (leaf 0x1f636c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 13 6 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 5 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 21 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 9 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf61ac2d83b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1722dc5a899) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1458da))) (.fork (.fork (leaf 0xda19431845) (leaf 0xe65c5250)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2644a893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xcb58f240)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1646c1580))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x130830)) (leaf 0x1f23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d239c728c9)) (.fork (leaf 0x19a2444688b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbc5712e0)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x5602c)) (.fork (leaf 0x1d62bc568ab) (leaf 0x149862))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xf3de0258)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227c4d897) (leaf 0x142854))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12581a)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62d459893) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x10c611266)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 15 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 19 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 26 3 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbee2bf88be85f333f468842f59ae205146b942dd9c220b72179c9f707e10bbe31b898485db0c8c1f542e793120f0c14042ad855a386a16ec2ad1c310afe15f898a85b720244c642718af6156c13842d98d1e1a2434b828f13090b5e28b8a0d0a310b5611486c9131d03362d280cd0b450b3e2a1811e859717cc29a42bf857a27b415f42c78b8a16f2162c98107860982161c8bf14a622f215ac5c50b922672159cdb906ea36ea158ce05080e381a157c7b513390ab670a81491c2d0aa64ac8972853f1624460428f831a0732146c57f118905860b089808517031c08f42898b4628942d041b5982206d460942438486262a143c9690dea22f2142c43b088a264441488c084ef0c544c4406d80da131c4c540ef8f2a03bc3cd4275930a250c3164271827e17ec29d853484df26442fd8923121909ae2ec85df049109a64c0855b0b69099e09f853b0b0a14d2132c98d0dae1e520ebc1d713c20742131c79d14721e6a130c15b1301097e33a86771339096e20883e8849b104c4a6898484931e94124424b854a0a9c088424384861e04124c7a9023d091e4c085bf144216e2122c93512460fc2121c98b0efa03d43c04241853a0a64088423f85460a84088423d9c6e391a0d9c1b318e508ee0d98c70847306cc6374237836631b211ac1b318d503160628b86846703145c2422d818a2e0a113c0c5170108960628b7e82a7054c5bc422382a62dda10fc15316e908760a98b728433054c5b8416f82de2d6a10bc16f16b108460b78b56841b05bc5aa420b82de2d4a104c18515f5081e0c28af8840b061457b4203830a2bd20ffc17115b105f60be8ac883d705f4563417f82fe2aea0c3c17f15710556555818702aa2a720f3c187153107864bd849683b725dc24341cb8aaa16f20e4c5c30a8216a20e3c5250a4e26720e2c98f0d8221fc41f41c38d8221fc37741c1990a321c0dbc6d9131906ce633800118d106c65ae854916bd06be31d863d0c7e190408f87370e7626720d6c7cd06020b920d5c157130106664778981009e26220c0c06900c505ee41a8837022505e626d898c82df2d3c09f8b5082a72db45b781038ac226040818563130905465ae89cd16bd053e5c48b8b029b04cc2c08980818b2dec0a18b7c80cf0314592400b80162cd4592814d0016060c0c28b3500ce2bac57d8b0d00162cdc58a8b1e829b2bfc4e28b0080cf2c9457089bb15c5002e0cc8067030a2bf40c18aef03022b7c0be8acf02a2053c0a9816f02f205340058e451c86297a005c00b14d905360a68a7a82f305e4542416f82de2a4a0a9c1531545053e0a78ab282a305ec5604067830a060c0b8817d02fe2c445898b0115f62bac5768ae315b62b2455d81ab02aa054454d8a9d152e2a2c0338a8883572aac2838aa683332c545914187830e2a1c0938a88830f0544545418595e20504579418382e2060456e4171830606140b8815502a22ab45578aa715362a7454b8a8b00c22a220c2c17f1579060e0be8aca830306040bf817b157d06060be8acc82ff2ad40018ab682fb2b0c0948ac482f7053c0b88ab0829f054c0a78aa082a705bc0a98a9082df05e40b78a8282f305e40bd8e431c8229720bdc00b14d505e60a68a7882e3053c0aa8a9e829f054c0a78a8e82a705bc0a98a8082df05bc0b88e411c7e296a0b8c00b14d105be0a68a7682ab053c0a88a8c829f054c0a78a7e82a7054c0aa8e3f1c7a29620aac00b14cd054e0a68a7482a3053c53e815102a638ec71c8a5482a7002c5314151829a29c20a7c14f02a238f471d8a5682a3002c532414f94e605364bc8a6e801725d4530400980122824005414b8012281c00541498012281400541478012280c0054145801227ec00540078012279c0054005800a26b40034143800a26ac0034141800a26a40034003800a269c003400180022694001413f8002268c00141298002268400141278002267c001411f92f625dc4cc411592f225d44cb411392ee25ec4ca411192ea25e44c9410f91f6002a086c8f90015042e407800a8213203400541079016002a082c6ed000d03fe374800681f31b9c00340f58dca001a079c6e3000d03c6370800681df1b7c00340e78dba001a072c6db000d038e356800281c31aa400140df8d46002a06ec577000d034e2ba800681a315cc00340cf8ae2001a066c56d000d032e2b480068193159c00340c789d2001a061c4e5000d02f62718006815712b400340a98956001a04fc4a9000d027625380068137129400340978946001a042c4a1000d020624f800680ff1274003407d8936001a03dc479000501e623b800280ef11d4001407588e6000a039c4710005019e237800280c311b4001405f800e11ac002405d800e11a4002405b800e119c0024059800e11940024057800e118c0024055800e118400240538006117c000404b8006117400040498006116c00040458006116400040418006115c000403f80061154000403d879e002201dc237000900e61198004806f0834000403582120012019c0e7000100c60718000805f01ec002402780b20012012c0550009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x8b40e08c8e845b0ecc64e4227876232aa10fc21f044e070464642278766326a10fc3b11951087610e821f0382322a10fc3b3193108761d88ca6836706cc10e83d318ad08761da8c64841b08ec10683d318a908361da8c62840708e410183d318a5080e1da8c6083d708dc0f583d318a107ae1da8c5e83cf079c116808b16ca087a0f3c14f1721061e0c38227043a08345b14187829e2e3a0abc20302ae0ea40f5818703ce0eda1a0c85d068109de37a86fb04ee0b7a074c13f025a03ec07443ed85ee0fb21d3c9810b860e9a257c14b12a225ba1d1c2db0f8e0b92041c2a5074501c6094808300e2018a154c13f025603f4074400980120aa2142c43f050912b646588e9117d070e00281c28957073c4eb81d28953260c30e8a0f0c35129e26281410c9a1f0c27540ef81de2632138c83304e10fc61f8899087d30fa44c843f387e62642252c6351309128e3188984894318644c1449f8c2e260a24ec61d1305126e3198984892f18bc4c24007800e1a9a243c5bd13010ae615c898a890b0004359447b828e23f223cc83d131d11de0a4894e88eb0014377444d8296113205fc0bf12f911ce0a084ea88e31e0c4c5446f8f3a2632236c797131911ae3cf898c88d31dfc4c5420f8002083a233c78113151196396898688c71cac4c34461827e03a215bc2b713150aee15d898a857b0af44c542c18582262a22fc12900c502e605c897c817702ec4be40c1818225f2014c127005105760ae898082b305644c0445d827e14d213fc27f1311116e41f898e88b321044c744578e46261a22ac843131d114e392898688a3052c4b7444f8e52261a13ec27d1311112e3cd898c88931e544c64447921e264221ac913132110ce0048972885b242c4c844298c2a260a213c839131d108e48a8990884324444c8440d921a26421f5c3eb1321098e131898c842304a425d42058afe235c2d3417f930e1212045c21101162d0c5a28b3b16722c544be80d5164a2ca458c817f01332bfc04c8b0081170814592840d12fa2c5458c817f15fe022c58042599a520d14695425184a20964088441f86021f9c171441d8bca092220dcbbf0b962f0220cc009086611420e5c9810b86072a20bc981048e03242e3811e882b23bc4608a3b11710ede1db8aa8840b081459642b18562382a209c2b11c1110361028b2e87530ea456a415782ae2b92201c98b0d8a1fd43be43ef930613141f744018e4e261a1f7c9830c7e18621f6c98b0602261c362878487bb37944788de687b730443218c1287af34a43d58d2a87ab001408a43d3989a07e462543d1983e30846088c13180a278c5fe43cf8c5a26121e6c2df13820ba20afc15f13010f163d387a31339096e12d899084eb261426c827487730f0c08e838e862f1be42408724859b16142c5811283f307e434989848507077c0e74269832e06540884207862a0c5c0ffc4d90a2106164c0855f06a9060e4c088ef04d105c616687ab131505be141898882a716642cd811282a3049c23d40c58b2a163c08940a7930a155c31e863080cf336414b8cda801705441dc80c502a605f45b5816f040e07fc0058171030606145a58b39169a2bfc58a806715fe2ce456880a712f9019e56c8aed00ce2c0459d84ff15c5019e57d8ae915f22c3c58f8067166107fe0ff8b09162a2c72103cb15040e2c7c599800b16990ee60a78b9482a32ea45d383b9172e05421dcc17d16ce088c1198217829e2e4a0bec21707720814599817d040e2c821dccb49040a2cb45928b471676272459c420582fa2c5458e417f82aa2c120bec15503fe2c2a0aac20507720f140be817f076e05521e2c3a915ad0ee60ab8ae6876f26241db8aa7092a2a921dbc981154e014455243b598b2001c62d43b39926001464a43b19312328412b8ca2875b358c16d8d64870b376c1ab8ddc85630ac470383731c090ac64c782b11c0e0e1470242b1856226421d5ce27029638a2104ce2f001238c2103c1ff161e08240ab818315d507fe10383ab075207fa1d5c15715d10ea6568898315a601b44be41a9835226120adc9831242151c30a415795c205e457140359302055c01a815a874f15542dd40e5930e1c9c396848301ca047a1d2c7f30fe226721d1c4c1098625f44c583ff05ee086c15c43a18c36260a1bccdb906f236ea1cec8d1117d0e6608181790c5206a21cac8cf117d0e4e1348112871b263c41f8a3710810e2e3098982819326041aa80c90b710e266088c130ca2260a1c2c40106e6263a1c1c3ef13210e0627a837b8d1214421bbc991127e20a448543759042208c08943739266260a1b8c0a1062a0b8a1aec35d06e20dcc08a4369866a0ccc08843678e6a1cfc08f4365839e07644f2866c86c71df44c543619076263a1afcdb9110636ea1adc98b023e12fc124878286af23644c343558b6a26021a9c1fb0232075a114c98b05a2100c11482b6837b30440de8c1286a3178c2ef899c869f17842f3899c86971bc408942b19c0a381c158892513150d262de8a0d0b750d163dc87b3023d0d0e4e7815c805700ac4be434190b20cfe3cc898c867b20b4415811285030a044c44339978a2f6a19bc79f14261e62196c98d09aa098a192c37b13350c666f781471be10c3e4ee81ce851f07cc14743099b7236ec446888f023d0c1e08f86bf0f090c164c6880304c50bf617189f505bd)) (q (ReplayFast.packedGroup 6 0x18ae31585a68c5307940ef86288ccf085c119466597ce2fba331c1fb03a1032e24d80cb079d07260f281df11ae0722330c255049e04420c5c1890316044232fc1df0232074232ecc7505aa31da186cd53061a355230bcc7509b631da1b7c36f0c2d196e36288448cb3078c0ee899a8a6f14dc22e46578842294c22346558abe23bc0c28081090d193631d864c8ca7282c2314579930a18f42bc40db80da02ea06ccb3b1672036406d81148743117408940cf819e0e82328c1130a721172326c641133919266908d3680cb019422f463783f618d609881cc8c67013408d42318462083a04bc09700fa144a2f3c62b0bcd18c617b82e08c5f168c04d85a88c5b0b3445d4205840a18ae50c85a48c53120c46b85c70b49189e6ce86259b623712310c315079918760b881148c3713ac27482ad09fe085c16e82328c3323cc219461786da266a30ac0850152144a1a9c1df06a5184e31f811e8c17095412782688c13235c2bf88ef1179181e17289f305c118165f78c048bfb17942d045e78b42169c0f2814d03ad175e4c384830bad178646b84008baf235c2e9c4011466113a2e8c4c104210a2e4c684d9089603bc14585168b8313143c345bf8c7e134424d45bd839a27540e940ab815616922ddc47f02a112964c285530c7a12922dcc541095218f406889850b5205341474307930e233c362809d88a6027423242439316090c12484c5060d16de124811f0d7e11c22dac98f119e205c2b743b987360ee21ddc3bb071d16c60ee81ef03ad167e0ee81ed03a5166e4c5811f049213142384595930a157c26c8949079d0dce49a8373131502f621480bd074115be4c785690add15ae2b589848337066c0ce81aa8b23262c49884028b1f023c04981108b1b19c42b9866c8b03027c2d0457b822615d40a845798aae1292013c18d004d15de46488c28aeb16442c681128ae7161c2c181128ae312040a8456f931e115422c86c10a8a047a07cc45901f20d822b6c6710b1219b22b5c4cd0c7e101e1778a230935009e04a8406804b009401380c08ad321fc440811e868726041a182608acf162446888c4840307c4100899a823700b4049811b00511396336818d0d0a2612271c19303220442198c21b041d03ee07d846082d30cc4197811082cb05940b48114880f07cc0ef811903b10dce1b98407131d13862768210861b0c343fa898a89bf17bc4c144dd8fde261a26dc6c7130d131e39a8986875336f41d444c39b2a36ba11bcd851ab208da25dcd2f1a8512e66828d1e896f341468c44b599be33d2259ccb519910ed665a8cce87630ed41d844b1982e30aa24ccc1718610f4e10c8c0087672fac60043ad97d6301a0c0c18117b50eae5ce8bb6846b2e745d8421d83d613946d541eb843a07ac2718d86843b0eb46cb41eb83d608dc2708d5a83d707ac26f8d4483d707ac26e8d3083d707ac26d8d1a83d707ac2638d0683d707042618cf6838307041e98ce0838307041d98cca838307040f5821d046a31f20e0c1c1196d07ae1c281eb0976310a1c2c319097230b218cc225096e3062112c219096a300a10cc21909662fb210cc18109622f720c0c08d044a2f1a046c08d04322eca0a7c129002608fc0c0408d8416053c5cf406382520234034818b00c50b2e2c6881d027e156c29f82ca829719dc0a587f311ce24bc4b7418792da12620aac1551652061c1d58b4084170554105838516550ac618c82b08a030c6428044eb89d614022b2cdb71b95158e6da8dca8ac336dc6e445599b6a37222a7cd8d1b45152e6c68da08a87353c11d453d9a4e34f229acd251a7914ce6938d3a8a63349469d452f99fa344a296ccd519d514ae66b8cec8a4f08b466041b3986e06ca292cc390365146e6078c228a1f3034611450d981e3092284cbe317ed002e0058bd28a0f002c5e841558a0e0554583450796062c6a104ce1f041108ce70e82088447387c71142179c3a388a045c08b1775079e0458bb88017022c0058bbc82fb079c5d0408b8a0e085c1198223011605f45b4450783ce2e92281c1e7174508267108208855b384c15642b19c060ac2280ce010561104e6ff841289ff37f420943199bb20c62275cdd706310ede6ea83b689d3374c1db43a99ba20ea2273cdcf075113966c983ad89c6360a11dcd61047508e66af823885eb357417a83ad1ad50bd617a8d7889c713842718d57075a359a271c2f51ae913866a084df9a5a137668b84db9a06131e67984c399ba0f4e66383b3838232ca116cc830459089e6408226843f31fc10f43b198f608720e0c23507620ecc63c81c119110ece1d98c9687630ec465241b3989206ca106cc470419080e6228202876b31040f54235897608d41da8c3f07a6313a1dac3b518b912ee61484b9982a12de5ff84b597d212ce5ec84b1978608965d78219829e2e6a105cb3f030d053e1d5814f044a08645b08b3d0415053e0a78b8c87572c9c1c2cb03162d055e54b8156847b2a540ab4209847a08241d58e2c8413082471a423d847a0e141d58e2a870b08247194319863237b41c28de286330c646fb43b7876e37ac1c28de0876f0c646fa43a9875237a41c28dde87530c646f9423b84760eb46b7423b85ea35f211cc239075a35b211cc2f51af508de11b83ad1ad108de17a8d76845b08b411b81c1192108de1d98c9e845b0ec46564227844e) (ReplayFast.packedGroup 6 0x19e61138cbe8473089c65e40a59a9a08e2051c0a301490f2e47783cb130117e633c898289cb17e42c4867109c9012e025870c847b093c14c86a6801323cc00441e583be079411e85a88c7f18fc4c2469b83be079411e85a2804f10ec01344e18bea13042704317862e261a0a7c00d029d150e029854289970dfc34d446788ce262a25ec5ed097a132c10845d38ba6261a2c1c5f30a76160c22e44c98bea132425e84e08757140c1d5474983f21a140eb4497892e26123a3c93f08451d1636288cf08a51d0e4a184208e8317dc206473f932210e41f5473786d2083a214c53b08511cd636289868e5f352c11c426f932220dc137472d905e20a41f5472b930223bc0644729931a13541314727825e1c9602680288e47264449186a98bde1aa2390c98d1286112a052c0a502211c7e29f845c8caf195c4c8471d925e114238dc6d50caa047a38cc54302251c5e194832b02210e2e4c1838b08511b364c186790a8e0e2c3664715862a0baa387c0a308bd150e02480410bd61ac225dc5430a950a4e14984bb13351256387898d07ae262a028c051092a2602327cd3305eb193c6a382f4869f2efc1a78bc08b87171c2e1441d977e2f04343841c8e23034c08f470f9a520b4c69544bb99b212ec66d470d86ea1af4242429399b633641498988852b0a4c14a899a89770a544c44237897608da382ccdb0e0a261a1a5c6f7069519ce4c081310ce51c2e24d8a1f09450dce1b989828e1304840918110817f02fc4be438b945a0e2a12bc25713111c064c28bfb07b6301460d40d592fa2c5406a462789d2136c31341bd9b8a13a2004c695001106d60de81b51335127e4c1863d093d1ba64c2807f01960a2a350c98f12421ba21e8c3970d410de661083d117f630120eac1d5137e0732192cdb91b760de419246ff98220304609469b86fa0454446869a8dfb136c6ce4673878606aa27ec67311be114227dc4fd09f6044a15ec4dd0fce0af216ac2d5130d0aee4c582c113720aea1e7c685079d01b6036897c8dc717dc49189168d37000c08f465d8dae121230dc8ef051b1bd414645f189ba1f9c15c415b82b6260a2bec6d5067d14562be85a88777206449f891682b717dc0ad40ff88ca027407f811e831f17c40c7898487230e441dd43dd8a2a284428c42ed8a8e23442d1420b93220ffc176405180a2262206ac15504160354592430d848218c210ec21d07ba1a6a10ec98f07ba36cc2b286e30c3506c61ee861a82af0c3432e81570c2e06c410e4543861a150a11bc65d061a08da1d4c3dd0751139e1ee84e683d706c432e830d02ae185c0f58dae85eb0c3417a45038362140a1d8c6170761087e30b821e863306c40ab83191861089e30b82268a4f185c29341e78362079a0bec1b102f9022e0d8808a87a706c40ab83d2844b06c40ab82248383055c0d88617038233d21c2c1b102ae0e1237dc15703620c6461541818362055c0c0408d8362055c046420b8362055c10541558362055c0aa42198362055c10c8c068a13002c28444eb87ba13aa158c3dd056114061ee8500876f0f741db44e987ba13a22a7c65d0a9d152e32e854a84730c3411c423b861a354411d464f8cba362226dc65d1b150b5626d82d5131504e6095812f022104de09b81390221192e1e88be517dd0306327864b023d02fe06089af017d119e2348a3308cd01b603689828ddf11144b184aa8ddb2644301894308591bae0908282813302644be46e9903215a422c46e782621b960f981d48dc70d7c6e2466b82ae06c404683390302106c5d6447d8cd626320a8c48b08fa0542370cccd195e32e236fcce5195e12ca24bc497145a0f3a2f8c5f1130518fe31f84cd09451b761748607049e163a36dc3c307961bd436cc8cf11851b4e33889828a0f1af41b0400b8362141c36d8bab0db21b4c00546db83ce002a36cc16d172d19766bf882f1b0106c60d889828c2f185c4c5865d130d0c364be830d130d1b4e0be808a8b6f16dc4c544ef89de134c10846d1810e07ec32f46298c5215fa079c98709020c5c07984008d9f04941dfc3bf071d00b64be809103be00b405d46cd83ca08f421446cb812a18c2364c131026622ea1a9c08706a51b1e4a08829122d13ce279849102a1035659d80d516711ade17b82ea8d6b13bc279811281cf03fc073846c8c33256c30c46b38b8e15fc10246b182260cf42ae82668b7f16fc4c246af82260b3429d862e8d5b00b401446ab8102027c28945178a76168a03fc51700fe1442354c9911286195a021c9870e662324232402b8056010c014428d91ae0a32144c8e10a8e0a22353c21b0d4919464c0804d13020f1c080812f0355153608980c50a9a1942352c22f041d1a8e07f80e7067d14861fb83f48a3f148428f899c8ca7194c232406f85220452032c06f00c91a861c8899a8c6b07cc31a45c38b86047a34fc98d12861a7626c84488d3736cc2b2861b0d3337146e382b31b4a36b234bcdad1b8105de5df817717811a4e20d8bad046912864c1863f098a127e4c1849f143212820aacb1502a908f62a3898282af08f40bf81568d1732e46664687977e17745e0416d977e05b45e0467b931a092419b82630daa133c08f465182f61942337c9810aaa21d40698486866f0cdc4c640ab890602ac2eb466d8a8217742d4466b8f52133c22546699b3236b232ac6551301))) (q (q (ReplayFast.packedGroup 6 0x2ce440a80d8875f0ebc1fd82ff03d2113241cc56b0af2047a41bc3db17f920ce46788170ef50aa646782a8812307540eb809104d11e7e38481ce822f045c3cf41bb9322063421d877e8373304460986ff037606e41ea47f58e2e1e6a2f5c5eb0fe920c604a8282904f30cc106482597921ee2411c4c109dd208667187bc902b050c29148139836204a277c5ed09dd204e6668c2f040632e2408c8bf1456230a407c8cf102e1b6451588be86fb0df46dd480b8e5e34cc405453d8a7a203669b84bb0c4b1cbc312433986722fc2405c2f50439202619c83b2900b336466d854b0e7226721c9ccbb199903164c080c50725200667187bd1a110a4666c829119b51b7e36f87bc8ff330bc10147f786722fc460246d9902e1b621c2c385076118962ac86fd0c4a06c21bec37d06fe04523fac55d0e3d1fbe29086588a8b1b1446785448b6b16d44c745398a72154422e479f83221e7a3f5c5410ce203342d4848101a21df425445b5926216d2363c9230d8d1fa63f386f50fc11f8e497892b1339030e46789310b220fb4260878101851f7608984e189aa13823edc1c1195d1f662db8a0f04851b8e4148963127e1b8a2a2c545108912d625984b48faf1ae432e44518cee11423eac5eb0bda044a3e8c055131a092426783048f9f0b6c20f47cb8f52119a3e4c6c310891d064c889230e811e0e4c8829b0f05190e60886431825105e0e58981023e123c20b47c78daa0cda323c64713391f160fc81d48717260c498854707151f0e29884ba86b70d6c089441383da07621d4c3b707520b76158841305b91b7e6628cbb199a1b7a3e0c80708651e3e4c786c30f1d1e860a0811e8d2f17bc4a086568a43102c290424d849a0912333c88711162672204cd330d2d07be0f781d087e726441fb840907e50b7615682dd0ccd1e7626c8949089113fe27f82dc8cd726441fb840b07e1153e1fb83fb133508763d0821c81331e7404c866a83631e840d841578f3a0264678854f02ad07ae678879d0132153c0f544b599e212d218cc0990f3a0c62297ccf10a5d0be667882f887a702643ce83d2844b02643ce8224870b02643ce83848df702643ce86fa830302643ce8180811b026404641558132055219cc79d067108663ce8099043114263ce850880171e740058be317f10ab63d082ac85bb1e8416e47bd99e233e23ddc79d17c11ee63ce8bde8f6b33c467d47b393220fcc4ef83ea8c270c5405082de88c318f430940ed81da11820e0c79d19e2026466281c0882b20a420a47af891616ea24cc49904051eb634285e90ad91eae241811e8f432634706894b1c1d0de66058378819f037406746438c8606ec4c2479f81da03ea3cecbd5031e2f5a325c98517fa3024325479b93220ffc14d83ea8417264421b829b0415131e66c84c719b51dfe4c8877f07d11e66222843b08451e5e37e8db085f7235c17d479592ce1e462c984148f1f263c43f8454896312c41d84697876e0bd434b478d982206e46094105820a0cda3c5c781117d1e2618a808905c5186640286188f0f10ec36540d5813203523b4cbf1180a1da23c2c23919a11e0e1ff83230416277c1f947818de61be4089477f93fa0e0a3bec5f30bea044a39fc18f0e7d1dee4608a3d117d0aa64778817117d05a60b482a888bb166422e477990e628e443a41839302123c0c1824702261354355412d825a04d4125477786220bc41714595930a1a3c2ca47758406306c61743e187ce0f840e7476f8ede10b2160c55f10f100be15c802f0581080e2a782028763153c1d8420d8a9e0832292c54f0a4906ce2a781b28383153c0e047739316248c1b1476f945e108a10ecda5045a36c410e85651b3206c46c8835f1b890ff60f981cc87f30fe41fe81668edb0ff42264635887218d21b5c10106d51b9e4c88923088d19964c88965085903fe60f837907b61992061c0c30ede1db407f40c18182260a243c9810aaa173424346358dce26fc31a476b977e17945e04769983a2f941d947118c5e1c442d447678d1e157c31c44cb9b7236ec44784ca80cf336466d806700dd16ae2d58a0b0b5115262a489828ecb016402e85b68ec72634124846b09a2098a0c2c49103091d862b486d510ed1d7e2fd85ff02251a5e6cc86968ebb33641b38cda8d8f17bc36346cd92621b323adc98512721904251454f987a17e461d408b8a9e022c3ac8bb48117022c5e64759977e2f045d689db1755132e6dc84cb1b750f2e1e589888c630a6c3184529931e151c3628427884e29241b045238a4614a408f4757887e025417e42bd89b201fa01dc7e709ba0af401d82b885db19c417647558dea205c47788cf118911e64c78479146a11623a9c4ed09e2044a0b5c989009e0c5413e416782d6059c4cd47519186289c45c474f887e04c40ec474d84d21c5c230474b9a1a37146908db11a6e1cbc37e470d812a077c187c30f03a11a9e18a866105f918b60fc81f309350abe3d782ae833306640d5446b931a092408f86d508d5124e2498280830b260434781848a372344316450d8a3614346088c1318122ff44f18bfa8c2f263c49083608b7313b4278817a8a97336466d873d130d145e35681270052044c0bf851689b716e44c1423b8476136a10fc23b0a95080e101821e83cf079c5e6454f81162f3a26dc4db0a9d08b626d8d9e844f089c30b822d1985) (ReplayFast.packedGroup 6 0x5a4453898c8503229c4c6416992fa26341e18529064610dc098838f0b1202740b489830ce21eb42b684e5012a26140fc877706ca0774371866b07a209f6189840f083105a64c6852907860c8c21b8131071e261c1ab858909e213b44c1867102d20a943f78053102905a621b84f70eee14a41e1832302620e3c1ab8621079a0b6c189874f02d100e6140803904f922b607784608b6707e42d948a7911e261a451c8e1130d1fae322899c8f8f13d43d64529930e260c4c789310a511e7617c85308f2701fc145478f81ee045236bc58f05c11ae633885470b5108ce40d8232813b02744b189908ca7248c121409d92ce0272249c7a70ca512163f5898287ef1e744c6409d92c602720b4c8a3130904b64c682490f8e047a04ec09d0646263c4c3898301bb24c4294409d92fa260c3388253113a1e3c1dc898d130e235c2c488b312aa22b4453895d013a0374152812d02d21fbc09384810496168c0c8824c81bb22743c788b312aa22b4453895d013a1ecc1fb8253079a0c4c188825302620e4404a818d03e60372126c54901d105a635c865c81bb19640ec40d1930615042d480d1095102764c1867104a60ee44c683c3130e235c2c489850d0a13642f4848505360a9409680dd05b605a416d82a5053626142f484d90d0a261c27b84f1083e02720b4c095083e02744c38127090215c424988430ba60334126836681bb26142f4898d09b21a1406e82a7054a19c44c386d70fde049c240811102d2168a06ec0dd0c76101a242c983130a17a4129898711ae18841e682db114502763f786b9090a02743c980cb08e105a62a481688daf261c35c86d7090903764c6898509b2261c06e894904c619ec1e2873b0bad1e3e4c3898f0d8a235c4c189310a8e22b41b0435b86b62632167c98f0ad211643c782ce91971c4422c4529931e23842944421932217dc49184208e87146450b85128c0726443018742918b04c421f838e918705cc08a48af8d0e1dac23546a3931e234440f83608ca71e8c1248483115d0d6e329809d062e1a8c1ad44298be610a2238c243049211c23f7c4e10fba04fc125858f009a145a3a7c095026207cc0c683910fde1d3a329c653130d16ce08185b3035522e62ed83c48e7b1cf44ce48af86a21692310c2530c41228e4c684d91292112434280cb079e228c3b148ab86260b8a452c0970d56169a451c9870906185403f85d301c61d4a450c1510225227e028804f0a2105be0db816e83532614208810103511a4e208836a8aa30eac41286930ec907fe34281fe8a6f154429b47698ed236e2252cbe517de12944c1489d887a258c4c844218842294420648999836083244bc717131d225641788b8879f26144a483ce880f101c4c2489189b2126a297cce70a5d1d3625883db13051cd64c183d307b612c232fc0950cbd06160c2898088a71cd4229470180ce05043ae45bf97de1c02126c5bf049a1f2a225c4d908950e563c083948bab09242ea83c48447093c3a6420984460822447c96709ea1fa23bcc5310ef122360c785f707d11a0e1b989230f650bbe4c286830bd20bba445c2691061222649887ca906f126441b82028f9713143e544bf8f5212fc23340a59a660292443c0890e290d564c0868906a90b5e33c8cd0818f031c16b48719a6a02923b6c23910e234822e0c19300e107a60f4876c85df26142a9863d05dd15d63d485c0874315d41d048858bd2118425444a5875a11d2119c6bd0cb9085e10b823285df0bbc50a84a491071c043fc48799676148c59c45cd8b9a173c4ce48778cc2083a43ac9ff07d521ce0aa823490e33344420cce70f711e7e15282a701461e7a372c1190dc91fd665787f49077251c3e047f5876a1ef466284b288e3283c238446f8f5211ba3dac4b30f791d3615286a48a73005c009874c82d3065400981688a4b20b42f98538844f149411341b38366089a293c5250a4d0ab60d9852684470ab41114217855a085a297c7b50a5d1eee3da8d0e8f731ed468641e783ce1eea045c08b0f75083661a820c8ecb2f2c3dc46978fea2642231c4631321139e27389908a9b1d7c2a644238846264230cc6971321109602f87648097011402543af884a0eba2f5c81d0bd50c7e34a8618847b0c7c11e41e180a20782361c04900820cf21d8c6c30761205619e88408b771c5c23143cf8aba0f3a246c48d0b7509ce13682730799203614d82f70c0d199e3338dba879f261426c83ce88bf01b422f421d9a120872115c22b041d08766fd821c8df71bec1d8437d86fa36e23b4c8871b751d2e4c289490d0620ea08bc2a704961c5c08b4475902a1da210ecd231a6e1cbc11d821d05ea34cc68a8d1c863309242b48475023d06c62ac8ce703621ed43a542038632080a3bccd211019118e1ff823f0f65115e2318a3b08ad03764c289490aae1de406e84a290df1c5c1f546259a6e1892433c2f70482181a430c2db03051fa640187e88c8f08c4194898e8713304460983890c8d15f64a48461049215f2425c817131e0ffc11f872c908710ec0ca860b04960f32420c7810fae044a41fc7170f65202e68e8d3710151f4602d87d083eb07d40c685bc8d872f9437d435589220d52211c9511236108a273c75f0dcd0b7627484e705b911d636a86c308e920f64c2894909b21a3c41dc55f092d1ef667287bc902b20dc60d40d99676)) (q (ReplayFast.packedGroup 6 0x3fc41349038de61d3a480c13907f901ee039807b0b4d23fe180860691fb138c12d489d8b26259c3aa4143828618723c6c78d1a5114ae2958cc519a121fe3308770846b035411a481b862a210a360c98f0d8221fc22a45bf984e16fc3fc4681976a209222ac455131d0cee6dc835f0676263a163c9810d020b1a0d6c89d03591b960c686e48f23094c4c3896310521e420f6c1ed03ee266a213c427131d141e4c7881b0a0d1e866048c1e847b264414d83ff047a088234ac6810d2a2672115c991031a08aa0f0c25303c11bde3b587a0858323bc16046d98dea1b6214fc8d1053d13ce37b84f291f702544be40c7818e0c12216c42d132123e626c880301dd23d6401869c91a7047c23084d10c71203e4c2868509b2032a22dc98101fa0f1c0d54355930215541aa422b932210441794213842608aa1a5c11306961d3a0f0c257101d061e0c381e088ab115450e845a8b5b151c2d648b98dea233c0d747ef86d220bc217447197ca11c22ccc5990bd51f064a2868d11da1f0238fc71f0596234a254c4a9132106661e581988f1b1fbc69543d58f1a0f5437f44a591ae23d224cc09512f9085610a822a80b3017402c805f131a2524096420381322f941d980d50aa212944c184990406190c37f800502ed10a6214898284d709ac45c4747932220a43a347938aae1e4a407c80f130d1f162a388c2822b12c432181148b8f1bec49f877e82d312040b4411587b61bfc4c280030f1a04522b8c03f069615c21e0c981091e171c123427d83ee0f0413e47ab8f5623c2181c3030f8a125a47bc18f031a1652415c4c508e51f5e41587d691eb1bd447a437184ae1bd41b8898887e3264437d894907e206344c241619302057c4db816091eb16244b381ae84cb263426c894904c923ce166833d0ef51e8634387a102ed0fd613483f4829b16242bf814d07fa2602449c2e305b60fda2dfc18d13062f942df444d83c611323dfc18f0bee096a091c1230e1912a640f84a888ef24c432087bf112611da478c57f0b8618aa311c25900061872076c19501d912a6490840c856f160c29d8623095108864c8826910e905c61108171056d19de14d84370ced23ae4c7854711a203e20f2c8d103c9239e4c088ef03950a0e38482828c2f185c4c7442d927e1d1c517842c91cb17e40ef80cc8b0f040c2af86728ae3161c2b84875932221d41c148c38ae6168a3b8c29b0cc91bee4a5898c8ccf017402d88788af7044c248857a83cf079c5df808b02fa2e5c4ec8bc083b705fc0ed42298ee20b5415b82290df5030e061898a8afb15f44c64047808e2602310c34b0ccd11c63108982850f0104143421988e2262a101c2030303060410c4885910a260a3cfc9f90f3d151649885448da70c8c41788ef05f5056e369815a914f229c4c7474f90361d3a39fc5ef0e7d07a618581e8897f12fc4c547cb8f96262a444c889131514e6007853885e7264417983e88e171c2c4c2483b8546230a319c2550c650cbe348883a84470cbc11143a386020e8a30ec61d1a511d1e3a38990803b007400c8176803f008c00f81768aef23a42bb40bb82fe02ea471c8d70afe0b0a46fc2b506911a764c689490d39050e0a18258859f234416743b986460ee246dc15302261e043a9857091b317942d248d585aa0ae230ecd2b092a18723b0c05d00b223bc3b04519899e14621d4c15703d6370c1d4437b892213c41bd44358bee248421a416b9312094c1e1816a917b10fc45e4297863610fc1298296917b094c309478f93160bdc03482b8808f0d0c0af80470f1d06be0d788bc8b6716cc4e9815891a7040c0d546ed931e151c49080f88c0726444b28603149a1bb2466c5f71242111a39bc7370221230e03485c082b701b40ad48a78a8e248422c4163822204e402681629147261432685e9080d223602a805706ce261a33bc37312421eca33acd2b1a5219d433b87ee906f10f44b083ea8fdf1ec43db899c8cfb205c33e474f8d76197239ec09510191bee164899a851b23bc414828c8d9f34d417a4265900609921b0c2d504360d84451898e8c2f151c30b43bb806a045205fc069017d0e8649083ba860726143428496850f156c1d040cf817a033c08f4281887a0a1c0d7ca4f1175035e1408731035d02e64be806b0606035c05c467d91de1dea07fcbef0c96302c07f466782261ad42b8447584ae1bd417e42e585b6200c172421981aa140c5da882517e2086423a89828ccb0bdc4434621844a20da2facbfd0df514a63338db886030c044be438b930613041c5444b931a200c2254177977e2f0420d898102ee230a276c0f3023d137e4c8896106ed13360c785f70505114e33e899c885f264449f86648843063c1fe84df1309028e051818b07f9106614d842c86af25042668638852f0e6c367404b8f02012c089409d84a6027206ec0dd131d0a063268733035d05a64c388e108a502760b48983013a1082126c7390e7905a60b4897c80df0a5c0374169850204c40b4818f0a520c8c1e184370b120a9c152898d07720e3c1ab8987130619c42f485f30bea261440a81270902044412685a285030a040b489830bd226142948323083217d42f986710262063c1e184370b1226341dc8391071e0f342908357072e0c444cd89870f02205427884810ae21694028849102ea0d0a20cc5e9130a10bc207888c82d3) (ReplayFast.packedGroup 6 0x1cf2084c98b0f360ffc34b83470f1d033e4c2894909ae193422b4039807202744c440b98c8a20aa01cc98d12fa262c4c4873d12ce25f414889850dea1d3c01c803f0aa2047435e40398dea1d3c4c589890d62227440b83a10416200c27a8291130a0f0c028877d02620d0c05c8129065a17d408487ed019e25f408d87ef0071033e06785670ada24a4474845281731df40a9811303e61c7a01cc98904a60f0c14d838f05e60fac09d813d081e0fe405c831100720592148c98b12fa262439e896709ea1eb2133c82104ce131c14886f70e6903e633885890b59033e33888e10a8e226423c80f9019d1b9e1d287448ccb130423340bd8ce2151c05e86e684bb094c332411b84ba046a373c98f0b1223442a388eb11951a1e5cb86870ff911964c8893f0dcd0fd640883f508c91af60f981df11f606340ec46259322206446645af897a044a29cc5490a71132e17c87c3036336943ae84cb036115e61338d088adf26144a485788953258c25445159b4a0964184862488d3015c02d856e822f18cc08b43838d7a11a20b3c3f902ce102c1c142cf931e205c16743a18bee25941d043398b5e1452106c3390419001e32280068773094c21b83b888d311a4422487588aa0dcc46a483f8b1e20323bac99107fe20fa106cbfd180a21d410645db8bb609621f4c2d70dc100763ba801d07d112265fe848913091d9665c876491b31bdc19c48ab810201f42d245db8bb61e3244cc08100fa16823b7c4e110291d963b787648c0b15042d5448997ca1814244489797fa30144c28899041a007443acbe5101112261f4801d0ee910d64c888190869061e0c38488901724c444b8682850f14ec14347b9931633fc1eb8d0910151e0e21b87828dc31b843dc46b389061aca217c82f085d194e329898a904b0ffc3d9443391da2514219481d89ee0b82074c00f09c603a2385c4b1003a0ec21daccbb076907360fc86850399198e40184f5057b1a1415e445191c2254c49687ed08a1021e043866289470dcc43a445789361c2c22b84a28ebb1d744c3406780ce26223fec87310111fe637b88088ecb1ee46628ccc8eb3094c1e188c4839f17e433881ce81ab035441287650eb208d231ec0a103f607321f4cbe513061dd431e83db17fa20221cec77f07d2263c417839c8f930dcc490838288d322042b48249098a11a2068c0d1017a047c2b487c88fc3120c46c47d7930610ec4148445131a10b23e3c7fd0cb71f943f0446f931a133c23745d591c2196a234c98b126211a20b4c169130d17363d385cd0ba9154647085508f8b17c43254551890215423e0cc05113105560aa88250eca1d6443947bd89a6241a281c5090a0506ce1d685f10a1a0f540d947bb875a17c4286864b03651c7e40e871e8f7333a43dc467999ce1eea295c6790a551dbe33c8cd2847308e4295420d983a083231ecc1d0ff1079e0f38bf28c03079c5fa400b83ce002a045c08b17e517c60458bf4875b022c005409981320eb21d9c09907650eae04c8bf081ab03541d5415582aa0eaa029c9810082014c02488ef01890ade30082b681870bdc061447191c217c20c0c18108e115f631e857c817f005405f474d91fa2642221c43b088505c60b8898a8af71d4c2bd428780a60a1a0ccc8ef033110d621a89908e4323e44c646f191ea263227ec92d09f903b619580ec87e324fc1f84571808215c2365c76f13211ac64ae87c08d3f1bcc3eb40c180ae0302321c991022e23f22fac8030fc117c62a385690d8a24c442245e18de21d3a2d9c58911ae06ba2b2c2450485154633887c48a071434281450783be242a0d9c8270365140e48281b289a7055428143d5930a2fec1ed87a0803b190c00e876b07a912fe26c89490ecd12ce4b387c68863094c2528986844b0894218449f84a61e2222bc98103f2040c2d944318e9a17d2212c43b0e79100e02d80550ec50fd647680d683d7115c4c3415783d6055c6e143e5930e113c20082d50be10f8e129843111550f7e4c789310a0d02fe4be858f017d0f664c285e90d0a15aa17ac9870f021782133c7bd198a12ca0bdc4830bcd038e0c6898513060f6c5fd8be507ce0f8c48a82570c262c940aa850301162fcc6048c1f0a12143c07184d3025234fc1ef83e507b2063c4be8b15012a1b2c1e688ff0c0e1ddc4c38caf131633fc16d8313131a345417f8cc51476149c1eb84e10982248c34f8721184e100c2128773097e209c4c78d9105aa1c1c3818239121a08c466d8cd105f20fd467385310f7212ec6908d370e5e1bf413385030b7e15440bd890684cf32e466688211a12347469982f51b3236cc2b2826707ae260c1ed8be502aa140c0458bf31812307c61388270472334467387b91a4234dc39786fd1b661a6404a81390c6616c424f841d172e23c41928879175a0ea2133c8f7130105ee3198b9681c7038c04a897c81c706344c283e707c6245412b8983032a065c0c782df05b61ac4088812702f6038c2ae826681c7044c071869e8d6306344c28983031e000435886f9130d245637a89869227205c1ce48cd927e233243ac92110e90d161a2898c808b011401f88e10902230a488c5f90ce2074a487c6fb127e0bca221c31501420a6c1754209842e110c10440c180be0302146c961051924362958caf04711d163a2898692170494187490793022eac20d8680920b)))) (q (q (q (ReplayFast.packedGroup 6 0x37ec27083d71a7e36440a084c5099e10a42248cc50ede236c0db80d50902014424880ff17de16942e98bad0a4e08d405f889704721e1417c80cf079609cc4088cd9108e0342055c8d7015503464208dbb0ef1033e13f806f80de0a5407b817303e2056205fc5e907dd024e4c3843b131a00fc37180730052263c4c483c708220c740498029131e0c744c686e3044a023c4c4809d11ae19c4270869f02a6104435882a5022e121424980bd017e049c27886f90f5e138c12287cb025a216c4318810817f138419e85830edd024e12d87b3017e06440c986610126163a05fc98d007e1b8c0398029131e26241e38411063a096c3d9860711fe06440c982f10cc20f3418980bf0c66024c32140bf863a1a0c4c686e3044a26241e388d70ce2138434f8153090a02fc18e898d0dc61ecc1fd83f30f7e26241e3867109c21a7c0a9810106da0dbc1a6820104461d34093804d067a1dbc29d82870b5605d40ac40bf8d2608bc3a681270d5e090a05ec86b10da0cda049c22f0d4a0d341b5408f91ae19c44aa815080e7263401f89850bd213643428407079e13844c3869f0ede1e040a987530f5e15f2025ccaf108233143c2403f931210944c54029807e034c0138028808b208406c87b4807309e41984029931a26142cc803909c200a43c08986805326142f4898d09b21a1420380290d62138411981530096205c4c388cf0d8a22ec4aa89870c8218ec1d283f4807300e402286f5130d01164c5803904ae034c14d87868073262c069843b012a263401480d30072261426c868513120a6c17b803f101a0b9427a81ff113e0112025c817118e23a440840458112034c14d82f7130a16642f48817101a221c4b381e1130e15dc1e588ed0236178407c84fb02a6033c3fd865a807f00a42c4803f0236261a01fc0d30876012c01488171312162417688d10a8e263401f895d008a261a01fc1af053e01cc047881711a2034c2c486710a8e18bc01f86e3126201a4068877d0705023e1c683df109a160c3ee406980d22032022c81711a2162433885470c5e24c435c869f008a1b1423885d50efa1314086887d0c3e037c1d2857480d3024c047404b81a610ec069898b0e7a2622023c2590bb2176a014c029086e034a014c02913120272014c0d302b626241e1825313160bdc05e882f01e2012c4c6803906660cd414d883f0b1e0b9417580e907420c441898029023a18cc0c0836909c6059c032814f02f21d0c1c0851103f2058402381a5000a261c3e488cf08d2148c05f402981e2262c17b815b1312094c14d80e9017a0ccc19a858f131a0b9441f8039078620bc02586710a8e261c07c85e111c215c40e2877d00d204d4026802902fe0a242d088c306861774264825c80d30da403481290d1a257c2c640698a8e19c4199898b105e0da4271812900d2053c2b982f302f21c4443d887d040d0976196811e840f147c3a1415b817a0c8c06940e989ea207205ec0d30096009c05e809d131102f6069898b009602f4112815b131a0e8440c892105ee151c14d83ff05720d841ac80e9107e262205ec98d0c4a262c4c386710a8e0114470804b0cee109c35d877d017903c6078809d131103c64c580d3053609744c4404b809610dc069404b8096262404e404b84c226144c6898b1312094c174868501e2012c185820685d3094c17b849f0ee2180a130c2e912ce1104130898885d3262c4c4809c840f0bdc14d863105d213dc10342618e7a034a0aec15d04c2040c0fc8496855f0abc131432d890617f218cc4830b010c2e40181fe85e721d422c41ff89ea07fa15ec2a70496198439242b7930a2fec1ed87c08523336c3828713102108964c8829b104902f640b80bc840718bc35040d18c5e034200fc01f101107a61cb8405061611320f3c00b0a1a2f940f341db88c20d5a0dcc01b0ff212c20c3c8d9110503e64ab80f883030e7c0f441518fe61c7209ec98711ae0544276411b92ce22e206cc02101b2089203ac01b004201d2060c13b0371019e08d81808047304c0608c108043008c01080668277015402b875c8037017402f875c8033006400d806682371dac10140f18072034e4c885f70951012e4c88941086900fe2a389310c5e063c0684039807206344c4897d02361624176806111a219c42a385a90c5e26142598095101a262c498803f131a13841ba85d501a609244c589310a8e13841ba85d5130a19c444280f106ea19c402582b7066d00fe338858911a2151c317803e823700e40c6811b131225f409d873d131504ee4c2868507b2261c2cc8039031e2634358813d09c2252426c876f0ade0c643c0883908ee101c03087330c761b9a08dc9850d0a261c4678989102e00e40c7897d09ea046c04e898b0772094c3608771131a200c4a482bd1071046e4c3896701f2261427a88170dea1a1436c857711da263426c85f50fca228a07cc7ed09f90206250847080fb2f941c2407581b20eca01cc039130d00fe338854711a2162419c82ed00c2061c0ed4039931a233c01c808100fa03e201cc97d0072046c09d8075102e233c03b88bb12aa010401f839511d223b434f8551004e26141ec85e912921a1426c880f1072228c3988318827b122c3b7408f8d2e023c406413b8d3e1df43628931102e233c3b7853f08ba1494422885110a6092419b411b931600e44c4897d094a) (ReplayFast.packedGroup 6 0x1ad2067c0cf02c106ee35580970b4106c6456862c82d31ad44504081930e24c440b8169060e1f5404041ad825606540ea41a591ae1bd414041939a3a059a0c8c83b0b75061e68e8186830317841668180830f193c037418191c21a6c2f584810695056e324815a82f71b7c41084b10d0e1c020bbc12f025608fc4c388d70dea0ffc16a821b062e04e413481290e5a197438c41598f6e0d143d8835102f505466948d2b05920b4432c40478f1a19d402385df02f501be6c881588053057446e83c4800b00a4002898d111e261a033c62302a100a60028029131e263403385f702ee01bc252898682ef05dc4c48067000a04c44c6898b0052263c218893f09ea17dc4b286710b1220a426f84b3093210ec20c84e5130a1adc1b283910a4209f4188865882ef00142528986826b19b409a411d81f212dc10f8871023905d60bf85a482e7347425a81679b2203e425b84bb0d9e05620b0c0cd042d019e014898f131600140b08067096626120b0c005094a261a0accd9902b101ae4c5806b05a60afa08dc56302350576249854104d616aa0adc0d10e5e085c31380cc82b336444c781090d3213a406682170562054e2b1810d056636920a8c64f09d2366434c41419b32042209ec8410dc2006c0c341358fc2047a08ec5590f2e046e06f8dc5042e13a4069404784b2011c3024117845a1582087c22d1b65043637e856082131bf46d940fb9a4634e207ccd210a6903de1d6850e8017002c28740f1875a1432076c00b0a1903a6284850c81bf37e427540d99bf21402069cdf909fd03466fd84ea819f37ec28040cd9bf613fa05fc06d042102e62c5813c815704244c8409d8156261a04cc38d05e5024e1a1815c811f1e8c2e640898cca262a039c489130501be191842e80d310ac0f440678f062642021c0430131019609080ec808703541d54005931a00144c885f712c60dda01fc1fb009e022417b87890c0e095414e82410272116a002c43b000900663f1851f017100164c38073004e010c46b898d007e1a7c4c485890ce201cc2708029000a0a9c1528019027e092c2c7804d0272145a00cc8d7131a1a7c33884e1131e1dbc09384810e2e138c08888c30a9204ac07d4005972e05f41d68043007e235c4c6869f131202746e685890ce2345404986e31bf601cc27083d71a7e00a46c8898f079a0c5459281550be214340028b9702fa0eb44c48043079a0c5459281550be2143416d88d7131a00fc04e85890ce234540498da50dc637ec03983d71a7e00a46c8898f0cce13142678b15075602341bc8019027e14ec41685430b06168c44b8227195e08e40328329107e331467f878505f2019c6e6886510a60a44068406788921bec0dd40658ce21a0c2144019972e262402183cd062a2c94333803f162a263426787a902820c4c16d88d70d3e02746e685890ce2345404986e300e61384014898f0ede236c3c0812709020dec0288cc50b4a2eb465785d3003220bc1958329117e138c36b83cb0efe171c17f840b08da01bc0b7401982fa0eb40aa85f10a1a0eac1bc8527011a05043388da51bf60f5c69f8d91131e08943418cff017e2ff444b806704720fa465c82f90a66348466684bb0f7214f400c8820800b01a4020813f0be614ec41685250a860a1c35785a30eba1f145d6811f02fe21cc0028caf0a4e3314296808f0652163c41f8cff05f214c40c6872709761c5c0328177036208343c2408f8eba37ec69f8d91131e089467f82f917ca14c45f784bb112e1db428a406991ae1624338876f09020334270878101b1010e0398027131227cc12a8029131e010c195824b007e027412b85b3049e163c0d6807309c61c5c0328589198a1b4c5d6898d0dc601a467f8caf1b9a19c468a80931bf60f5c69f8d91172e02ac06f898d007e1ea40398989049e09542718029131e010c195824b0b8e133c46b809d04ae162441788bf011e160c432846d0ffe14ec2f984c50dc61dfc20589f30dba0bfc25686710d62034c067849c81bf037c2928543023e079c00280d5046a05dc300864b041a149c11c87850995037e46b869f0b1219c43b787530902033409e40cf8c8a1f8a047c98d007e1ea40398029131e2624127825509c61b8c021832b04961dfc207840b13e61b7417f85c7013a095c2c788d70b1220bc45f83cb0e2e0194369869f0ce213843b788db090201442d285d3019e06dc19b404380e6009c4c4803f131a01cc127825509c6235c34f867109c2010c125813f0ede12044618549025603ea021c03f0ce2162412b898901562e5c0be83ad131a1b8c014898f00e6093c12a84e30cd601a467f8caf013a16cc4f9808f11ae1a7c6e68d15012637ec35884e107ae34fc6c886830f66171c1fd8be5090a022c249850d01a61d7408f86d50d7e035407f8bef0a4e037c3ff8cc50a5a0be429884bb0a2a3484420878511f606b418b80430e320e245fe87c081bf093c12b867108da05e406c813f0852163c22f8660803300641be40d98d3e16243b78753027a23ec47f40d3931a00fc04786b111ae19c42c4869f090a124c12b84e1098a133c06984290ffe1dbc46d84810a0a16942e984a708e6043c3f540d3972e05f41d68be5011614340398029131e2624127825509c600fc4c686e30efe103c2e3806919fe32bc4f9825711ae1a7c04e8dcd0b1219c468a80931b4a)) (q (ReplayFast.packedGroup 6 0x202418b823b096220543fa84c1018634243b98186800300040138987000a000408c802f001e263c4c480051316109440b88cf00020d4c4c6811903be261426c894904ca00e40c789e1002e07e432f4017931a261426c8803002d003e4c5829b0002009c00280010232003c0174039930a13e435a87490aba125a017c43b1061003e000898d107a26244c2894909b2262c17b8005032e278408c898b012a182c319888b0d6e003c38b8038801f00140cb89e113160ffc08c80950c1618cc44586b70e2e086c109820f04f600bc0b280928003261c4c58005000206340f9800f1312109437a88d7010610ec0ea402587fe21ba000c98708760254002800f1312262c21286f511ae020c4c285430002003c4c4898b084a1bd446b808302b226344c284d91292063c0538005032e065446b89891316109437a8543001e200c40b85e10d921ad403f898b001e26344c484250dea26142a185e10d6a0a6c46b88170d921b6c2a3818f1292136441e83ff008e049c02685f50696024c26e80bf08960584012806b00760eea023c98b07fe003c4c68989084a200c37a89850a86178414d88d7102e1b2426c8949031e029c0cb81950e2e07fc10d82bb008e146c0c082cd02d209443a48839068a08c407381c280ff1b0403f881711ae1b0421288030dea150c2f086b5053611442a384d90bf2060425e80bf05ee1f1c08f809910fe06ec43d887d03d101fe043874900fe20e2000c98f000207540e681fb036500064c583ff11ae262421286f5130a150c4c6894909b2003c0c780a70002049c13282f70e42112c35a87190b5e0a6c2fa80bf023e1fb424180848003065c0ca898b07fe235c21286f50a8626344a484d90e2e09a411f800104360aec02382cd02d206bc1a2825104620cfa041c131026606ba023c08309dd005e03f898f131a26144a484d90ad620e42b486d508aa03d419f400f801e26244c58425012a2634002843d03be1b944c2894909b204641a98749092e15740d9400f812a261c00289891316003c0c68635087a0a3c2cf81f3035a12ac488812f002e05342128a3d109612b45cb817d17ca022c0f1823f1b9a07c46d2895b12a625846808d15131a309c46b8047117e33144778bad021600140c68635198a07cc4c6804717fa2e5c0be843d17ca022c6e689111a023454613835f0a8e18bc06a82350a062fbc07f889700e624341f482f901f219246578cb9199a044c002828f025e262c0f981ad047e063405541139b1e1b0410f86ff0ab2034410b80cd09d237143cb80a51a3a342436f8821096200843fc410b931e36441ff877508c606443bf80d5195e2c94207840b0a0603fc4398293104e01cc29683e919720be407c8649199a087c4108d091a3a02943cb856301a2085c3c780cd067606f200bc18d087a0534212823f12c2263400b898f130e235c2a184d9087a0634425823f12c2151c2f081810c5e1ad409485ed097a02fc2b482f70b76026200bc7750efe069c0a7400f9312262c2128a3d12a626344c284d91292150c00b800d024e003c097898704ca0c1439088d70d6a044c2d787d505ee02fc053811f0906042c10889888217263c1ff829b0109005e00b898681531f842f28a190b4d02164c384d910060f9415f873b0152021408587b703d214720acc9850a8600140ea81cd03f606ca00bc9850a862624002898b084a005c4c783ff02b2261400b898f131604ac11f83ff087a2624212898d0f9a1bc40bb81b70f1e04e438b887682b3080400082a10652086c41b818f02b207e40fd81b282b326344c284d91292029c4c584250a861ad415d88d712b6254c4c6898b060a0bdc0ac82b9017e0b32100c9850a8626240028425087a09a40ea81cd03f606ce4c6898509b2200c13286b5040d005e4c4898b084a10f40ff8015002e08444c58989000a109421e81ff102e0d7c46b898d03e236945cb8a3d12b6254c4b08c27026204cc4eb8dcd095a011c58a8be51a2a34040be808b01aa03fc5f782b7198a220c1f48649036614ac17c80f913160a8400b8015130a0f6c5fd843d049e21fc3788b25036e32bc65c8ccd00ea342468e80a5047615640688217019a13a46e287970402363a108c425130a150c4c685e10d6a151c46b894909b210f4401887f0e42081c0e68749031e17e40c080a7097a047c18c889907b9081e4c6898512921e4c24b42018e2e0cc20f8c989000a262c2128a3d12c210f40f881f3031a18d4208814d04560a3c0d6882f063a04bc11f898f09460e742a388d1109e11620ffc547131a178446b89851292001413484ab030204a42f6813902c207520f8c98b130e26144c6894909b2262421286f110da125c33f885510be09943e683c7147a256c4a98961087a235c0ff8127009a095439387d502de05fc3ad81f083ff0a6c11e898f08aa151c16a8479044609a425141f1849a10020f4c67f0d222672072c8d702ba254c0a540cb83f226344c284d9089211f40d880cb0c2a03920b0c1fb03f226344c284d91006058203ac6df104201d4258409f930e235c4c58923095e001404a843b09b217bc26d865311560274241825704ee1bcc37c85e7079a1abc2f1809f0bbe0b6c04483c50d22144a0f3c98711ae262c49888890a8e1b142c883ed0c5e0c5c26087a50b360dd4388854483c3127c05b808682c306c437488a50b0a) (ReplayFast.packedGroup 6 0x27424080f3011a0ecc37f88e500e612c412186530eca1b7c1b982210439008e21d86130b82198200bccc503e60634488813311ae14ec2d180490d3e0104357882d07ae33fc6138b9702fa2f9404580e9055a035407f882704720be42988d9109762ff46e6808d076601cc3b28cb90c92333439780110e0e1c1410c8821004614dc68484b10ebe05ca008cbe5172e0ecc0f9818d122233fc09988d71b9a0f5c6138083117e23bc5d6870b0dbe342468e864f00de242426d8652801f263400083d71a2a2624002842519fe002c6578c27172e05f45f2808b01d20ab40c6843b012a181c06a80ff104e08e417c853105e20bfc0f989110b3e23fc69f80dd0c6a1a7c6e68017013e33146c8877f0f0a12ec208840f0816369419282930ab221040ad400b800a002c08c898900222634000869f000a002c0ef811906a626144a484d9100600e4103843b001d0046008843b0c660a944454011800a002c0ef811906a626344c2894909b200044c4843b012a20c4319888b11fe1d240c7860b10860b6c1fb86d51072025c30a81eb05aa1b14323400f83f2197a005c98d130a252426c80010d3e150c007843b054a0a9c09c800b1006208c37a86b5102a0b343d781270ec609a42ab83028017263400083d71a2a003c4c28543053633fc5cb817d000a2f9404583d507b62fec41e8bad0016309c4138227121a0be42988095054a0a9c09c85b10876016406e8cc5129213644c48d3f005237341e1832304a623143bb8397195e0044007898d0002261415282a70272262421d80291b9a094c1e1809500b2235c4a484d9107a063c0ca8269057a01340bf8093004e00144c481e1031e0f0c4c689851292136401d898509b225240c780a7037e02dc2c388930c7e0d9c0b7403b8e9220e430a888d05b60b9a013c5d3116e00bc3a480a9107100460ea8303039a073c31b81fd0206155c0088b25064a009c43c8d9102aa17b425d8bef10722c54441813b0ed6012c65c8735038219243fa8d0b0e5e3474086864f1b32043c34c83a8805f063c4c285f9037e04d42c3863e805334fc4c6800107ae345400789850a860a6c67f8b9702fa00145f2808b07aa0f6c5fd883d175a002c6138827044e243417c8531054a0a9c09c80950876016406e8cc5129213644c480291a7e26344c28543053633fc152843b00b22e5c662883d175a252426c8bfb07ae3454613818f07ce182c13480a7195e049c43c88150982174458a80d50b7e1d9465c8649199a1cbc11d802f012a10ec4c2854311ae205c49886c50a8e030c366884511261d244298496805f01bc3278d1d1a122084133813b164a142c3b1402983aa0c0c0e681cf0c7a040c2ab8b2510f205545f7888307d219243978caf1972333400880270bda18b441c8b150c761dac03a81c11a1234740b386c7124625644a880890052035c45885d6804f235c34f8815059a049c24085a30a72092a008c8d70d3e205c2a38889071611c4166862e801f26142a188d7131a000434f800f0262004440187d10fce208c37a86b507ee20541668621036e02540b58061017206cc47287488023001400781311312000406e84390646235c4c689851292136421288bd012a094c2d882e111fe1ddc1e6839105b60c4c2a7873f014e00440138197032a00041fb81b71312150c46b898d0d3e252426c85f9016e1c9c39b82d5062e205439484c106b60d8c45988a9116e24bc197815c804f07541f580cb11661b1a008c98d130a0fdc36a81310a86235c4a484d903ae1d24316849710721854355863b10ca214c24185d708f60bd44598729029610cc1e2400f930a150c46b898d00021a7c4a484d9004e003c40188230dea098c16681af050202540b4895312b61d8c0ae802f014d003e0138dcd131a000434f8b9702fa03744c283db17f620f45d6800b198a252426c83d7131234540028c271a7e109421d809519fe181c47f85b117ca0bfc178808b195e0f54156882704720be4298803b131200142128cff130a0f6c5fd898d107a2eb40058c27012a10ec3038caf055a2e5c0be8be501160f54413823905f223fc69f80271b9a150c46b894909b200041eb8d15031e182c00780a70c260f3409380110e4e2c9416d8815016e02bc0aa87290806030c0488b39162a16fc20e875d0096032c03e81c11972192407187f51a161cbc0c9403b83aa0c0c0e7863d095607f42ab8017164a02c41928d9102aa2ce458a84bb17de0ecc44184b10eca32e43fa86491a121cbc68e810d0c9e01bc6cc8653021e1a6409d876b02ae0b72017c18f039d009e6e689850a86235c4c680010d3e252426c80050266009c41186f5034a0c1440a862102d2092404a8061014e23940c784aa804f001409789d702662634000869f172e05f44c283db17f620f45d6800b198a0f5c4c48d15184e34fc212843b012a33fc47f8be5011632bc1ea82ad104e08e417c8531001e244404f80d5046a2fbc441876519721924666872f0476005c037864f1a3a342441087f5004206e200bc54301020e2c3c0400f931a0f5c68a842519fe26141ed8bfb107a2eb40058c27012a10ec3038caf055a2e5c0be808b07aa209c11c82f90a6233143c288ff1a7e150c46b80dd129213640c7819704d2206c421860b014e1c5c59282db042a055443983f70b7e04f436a82311972192437b82d50e5e))) (q (q (ReplayFast.packedGroup 6 0x1404a801700062f9404580011322111418781dd03c600ec1fe898d084211944c582f71a02009c69f893f1a2a309c46b8989198a181c33086a710ce0a6422382e30eee2c940158725009a00e41b9892105b60c4c1928155195e02b40598da51b22140c07f8b151672209c0468043121a007417c83e9197203e466684bb007e07cc680898b000226444c6893f1a2a2e5c0ce869d09b21b5413181710dee007c2bf855f039218a434788d2803f00040028c27175a19cc0d580451b9a0ef4684811b02a2007a01fcbfd007e342403a80c1104100fe2ac8d1d01f61cbc3cb8dc5023603646e682170722034c0a88408803f34743cb86490149000e4c68001000a025400b8991088a10842328987000226444c2898d004e262c0028445012a18644908d911a02005c210895112b232bc0258b9702fa2fec4c283db01ee00146138001132211144c48cc5195e0ab44c68027012a18644908d9106e60bdc3038299002e108469f8d15056600fc5928595001605545d685f107aa209c48682f9007a03f45f28bef11060fa465c80f9199a12ec00f8d091a3a03ec397810d000626144c684d90b2a0f1c46b8991088a24fc01388b504a60b8c16d8023089203bc0e8815f10da17e431f81348007373406f821701a613a46e281091b32193c31180eb0005012e6d280310b2a002c5d68be5172e05f45fd898507b603dc0028c27055a2c940aa85f107aa209c48682f911ae02544c48cc505ee34fc68a898d002e00045f7888307d232e407c8ccd0976007c6848d1d01f61cbc3cb85630092373403483e304a60e44171877705b6008c0e881dd02a20c943278dc51b3203646d682171b820edc06940498ac6046c06f8db91b76085c1bf806701a500be5928b97000a02540008991088a10844c68595175a21cc0aa898509b2002c46b80271316262430c89211b220dcc66283db17f60bdc680893f1a2a309c330886705c61ddc392804d05b60c4c011826301de07540e8887917ca078c0ee80b317de0c9458a817111060ecc37b813d09621f6c36f8d0b097203ec08e8dcd116a00bc1624031972e05f45fd898507b603dc0028c27055a00044c8898d004e02544c486191242364448c8cc505ee108469f893f1a2a07ec31e80870f121a9c027849f06e2078c0ee8be500623734045819907aa238c41381ab121a1e141e483bd04da0be40a88cd90a62210425d86490e5e1e5c08d8769064a051432681e91121000e12c80030091007e5cb887313121b7c0bd801f09610126694849505560d7201ec985131a00040138991000a111417b80950c0e0a6401f84d9001610842ca83c711ae18641b9893f0cc2219c1718725009a0b6c189817f0126008c224826301de0744436816f0bf2078c0ee80b30c7e00f4114813506ce22c4227403f8002264424f8371007e23bc4714047878e04040f988d7012a058c33081110e4a19440bf857f0b960812020c1dd03dd00e61e3809503e604041fe830f007600e40b1818b0bf219842bf85cb02ea1c9201dc18907f900e632888668047263426c89910bde250c31681f9004606c4308860f0375005e00b8986804f26444b088290859005e013801680531ad43f44027826604c4000899112c2235c37a81ae80471aa44c84017802e1bcc00089910df21d7c4c68023124624fc32b40238002264412b8095025e04ac4c587d70619005e00089910fae26244c680011322008c49188d7026604c41618095025e275c09588670e8e20a434f88ed11d211944a8875f031e005c2408911004b119c30685a2804700044c88095025e04ac4c5824105ee26243eb8606802f1e8c3d3825f02b9002e4c284d91292002a008c1c7023d003e6e684e8800300044c3400b930a155c053818f06050006002800b03e6063421d81d502320014000800b03e6063431a8133001e069446b86f50106256c0088bfd12c226343e88803025e04ac5cb817d01ba1a7c6e683d71a2a309c04a824b0b3e12ac4888be50b8e1dfc0f180e5011622bc208840f08161ca418283371b4a0a4c66281790daa005c020882d11e61abc23888ef06121bfc6c880d5175a1e842818235104e14b4039880905ae12c429786df0a6219e4324821f0ab2034410b80cd09d237143cb80a51a3a342467f80630049005e37a898d1006235c34f881502d21204472867a802326344a4844b01ca0254488400f931a00041eb8d15131200142128cff184e2f945cb817d0116002c0c6843b012a12ac097812b0496181c58a80d501fe209c6578133001e02c459c80b500462c9404680730eca192407482ad04720be42988d3f0e5e08ec0f9802702f206a46d282ff0b3e0374178870f0cc20f3418983250ab213545fe891111fe18d46e681e71b221e5c6e284e9019e20a400b8781013a0042013c0051312002c095812f0496063421d80950956181c05a8023164a04cc0078b1501622ce40f9891111fe32bc2128d3f0c6a000468a898d03ce005c0028133025e04ac125800f0016063421d8095095626243038b1501622ce405a898d000203742e388ff084a34fc31a88d71b9a009c00a824f0652202c1e682db089208c416a831706c6130440a402797fa26341eb8d1519fe32bc0028c27172e05f45f2808b01d20ab406a80ff104e08e417c853103e6025448884ab025e04cc46b8901025201c43c08815164a) (ReplayFast.packedGroup 6 0x26044c388d70d6601ec4c680011302261c46b86b304b22e5c0be89071756000c04a8829085a258c61388270f76009c69f893f04e22ff468a841b05ee001c45986f30df21e0423a8371198a2434025875f05b62c94680803100ee135400e879d07d236440778b150c9212ec43c83d307621cbc1c98079001d001e4c680271312025417b860705320a740008981130e235c3598259172e05f44838bab000620a42168963184e209c3dd895912a234fc49f88ef17fa261468a841b11c6094c3ab800d07c604dc3bb82db164a0c3c11a867b009e00742fc81e303ba34041928cc5121a2f943ce83e910121924397823b195e1a2c0228d1d0c9e045c00388d7127e00044c0857f1206248434d80690cad001e6c8814100760824069803d0cd200dc6d2823706360efc25b839107a206d40a484b1096a336466d801b0a961d74402873900221a542e2800680f7262c49187cb025901e63278d1d195e011203bc829085a226c4ac8951127e263c30b86ed114e151c49080e110f621f432b875f002201ec03b80790a32170a027c96312b225444148001130223bc4c6857f012a263c48988d10a8e04dc453830f10f617e40f282030b8a013a03ac1dd082501064a185ef09b20102039c98b0d060e8c121406180c223fc32940719302170c20b804d03f20e62008c51f002101be03680ba80d726042bf868f11de157c4a4826500c60f040c287d50e42234a033c6f50c11016646b86b300c100765fe898517562e5c02c887300390186033898a80bf153c1f840479302011c030405b902e186a02bc4cf018d007e40b801e8083017c02d80570d1e0102034c4810ebd019e3f3824280c726042bf88ef008d018633d86fb121e1592024c9910b7a0a0c0a782a303421dfa022c801008a012202cc7bd175626045cb841b10e61fda010c52d0472008400d86f70419015630080ec8047008c1f0405192922604473871b0581013e26782ae809b0d244c0404b932224fc414869f09cd01261da85788067263c49882ce801f05040a98033042e034c01c800f056636943344047874e28340e540458042006c08a404383f21a242de404188c2047c2a98638807b370401e403f8f0a2104324821f0ab200d410b80cd00721e5c39780a51a7e34744b38801184e204a00bc055002d003e6e3800e807b371c1db403b9b8a036201ccdc5001d00de6cc84c2806b373406840339b9a037a009c013132100264038008800b00144c84031932224fc4908656805f2644414842c80570c440f6401780ba17bc00b402593160c742088564804704843cf401f9102151200bc55f0d1e076a009c43706461eca006c25301420c5417e400b80a20312002c96306ed000e300864a800300044c88829000626342164003800a002c0f98003088a197a005c001132226140068001130a26444a0882900161b2a006c98f12421862005c00d1b4a26240018001131a009c3198005012a34fc4c287231a02262c68a89910bde077c08c816d184e111437786d10cbe219c592861903f200cc41e800b09a624842b58be5198a2eb43ae8d9101161a041ea850317de209c296888305f20fa407c84bb195e32e466688211a12347407d872f0f2e004c1cd875880273734024400d800226144c8894110521b2c4c48003000a00044c68297130a1c8c4c58987012a26444a088290bde11144ac89510cbe07e426c8275093621a405e886d10ae035c34e82db020e11d432688c908f622fc2ce4003800226440068923000620bc002898d0e46009c49f8465130a063c2ff85fb085a1e6421181f3012a24440a6895903aa04ac0978013130e235c40a815d09020092009c09510ce2622006c00d000620bc000898d08590036680898b000620bc5cb817d000226440028c27088a258469f809505ee26243038037053a263468a800d027224fc07884210082111c490898f1b22005c0f98901061e00ec5f2818b0bf2078c3538661009a00ac5928987195e0bf43bb872502aa235c00982ad06260c940bf80ad01fe369458a8b39104e02340218239003a0be43b28cb901f212ec2ac801f0c921cbc3cb811b1b8a373406c8387116a08242d180d30c220edc6098dc11b5a36643278d1d1a121fd425883b317fa12fc0cd401f82a2050c30e83bd0c5200d200bc987000a2e5c000899112c21114001898b05ee02543038037001a0f540be80f1184e209c113898507b62fec4c6893f105e0a7409c8421088e24846c8898f123234544a889591a02235c657823905f233143c2801700022644002844512c2025417b8607131a24fc001882f053a00dc09c8421088e24844c783210079005e6d28031164a00bc2ca800b09b205540198bad0dde07540e6887303fa008c3168be50ad61ffc31d8bef0eba19341a78529110621040a388091972054425886490fea12d468484b9023a0c9c6e640138272011a006c17d17ca022a001c005002e000c4c780011322207c46889210a8e116435180950026007c2ff8421001a2124365400d801a0a1407082cc803f264440f840c8027005c001898f000226444908005012a1114210898d127e195a006c43f088a1d42001c001132220a40014009927a0022001c98d000210b40018015002600340028095131a005c0008991088a258405189850e46262c4338988800726340008991127e1b2c4c38b9702fa)) (q (ReplayFast.packedGroup 6 0x40018009000a003414d898b000e02540ef898d130e006c124869f09c226041218467060201b4037802d049604fc00b400b84aa2604477812700161ab2007c98b131e22242da400d931a262404a8011130e23fc006898b001200044c080030b26003c00a800d1316262404a8011130e1a7c0018001130223bc47f80090b2600140c6801b002614941aa87dc80271ac42e3898b0dc6090c124867b025a0dcc497892b05b6284c3ff80130e5a0b7c12b88111192006200dc69f1302164c270848f048e014c04d80178f0215ea00ac989012a00443038987001a262c00180011302263c165801f018500464c6800d1316261c4478002801f2614177874b0caa13443ec400d800226040018593000a262404a880d12ce261c37a875511de263c1ff800d04a6182c3c8889507d50036002800d130a02544c4880d05ee0024001800113021adc38a898d05b6198c177894909ea0a2a006c005031a000c04a8989101a259c00089810b26001c0ef89870eaa263c1d783ff0e5a1e54129812506460e4435b81d90a4200aa004c00300021a244c0400380062634000883d1301000e0038005001e0ebc4c6800d07ae002468a8c271312077c04a8001175626040c681f50246141c2bf86eb03a61e7c2cf877f164a07e40fb86fb034610440d0840b09a61ef400187bb1b4a0a4c4138011029e1dd2008ccff130e00446c88015131a1a7c4c088ef0df6200c18f87d1002e200c4c0818308fe13ca00bc46b0aaa1cac3378487009a1244417833d0d86173c34180890052254c1e240159a7e181c1788caf064a08e43ce84bb0ab200d410b80cd00721e5c3978649108233143c240118d3e260447788170552007c419876104ae1be444482df10c2047a007c00f131a000441e8980801f00344c78931000a262400381df012a00044c0818d0a0e15fc375879f130e1b14467800f0c0e007c213853f0185003e4c788cf0cf900360008007131200144c68009001a000441e8980801b262c14d809513020634091800d0eea0054024400d9316025440689870dea15fc28382a9131d00264c6800f002200240068984802300144c48007000226044c58011002d003e00b898d012a2624002800703be003c0008981031a15fc0e981f90022262c491898700c20f02004c923012a001400381df131200044c0818d0a0e00442bf81d303f200244c388ef0aaa1a7c3958415009a121c2488951011e02242a64017930a17bc4c680010b2a2602008c0950afe141c4068961082a261a002c991131a00442fb8004802300044c08991002e263404a8041130a00444c3898b000e077c1878597003a294c477801b009500760008981002e26444c68041130a00444c589230e8d006e2328491031e010c0644017931a006c4c68001130220f44c680951312005c4c386f90dea001c38681230242219c025898a803726442fb8004802f263400b8985132217bc00085951301005e4c68991130e00444c5800703be006c4b1874104de005a00dc987012a000400385071322260447788e2802f20d44c58923012a00044c084e1002e15ec124865302fe119c18080da802f20d42c985b9091a1f72008c9911312001c0ef809505ee26340088027131900463038299053a1c2418784cd0009003e1f38022801b00040208980800f001c0008062800f262400089810afe263400388ef130e235c359800d13161a7c4c689491302061426c87d50afa1d9a006c001012a0034000806b1319003640689910bde20a44c689491302157c2bf868f002e1c6c028810511a5001e0008981130e235c359898d012a26240038991130a0034007880d1316092406e818d11de15fc00d825705f61b4c00888070ffe00744c589810df624dc42c8245009a0b1c12185c90749007609683370f962174495892f11bd00464c580110cf5006e04a8989131a261c000898111ae1acc4c28007001a003c4c8880d003636444c5824901ba33fc12c818d11de2e5c0be89071756000c5fe8d1500aa15fc20d801d130e02544c48007132200044c2800d001e20344c580dd1302235c359818d131a15fc37d8937128a004416d87ff083e090c10c892f048a0ad436987070c55007633d812d066e0b6c4038a130ffe331402e87cb083e166c37f892b125e009415a8caf1b4a0134293834110a608d445f88c11b7608343fb80210e061e7466d803e802326344a28a39126e1bec4c5824911ae2604477857f04c61ca423780710d7e08643f987f1056a01342ad88590f15003e4c088d70d6626440c688ef131a15fc41980670ef6263c3e687d3105e1e6c023898a801b02544c489870002260446b86b3001e001c4c8880d130a262c06e818d064619ac04a880d1316037419182530eee09f40c6898d0022262c06e832304fa094c0c6898d012a1bec2e38245054e0a9412187cf0019004633d82db00e60b8c15382a505fe004200dc98b102e22242384011826e01d41c8899a801f00044c0898711ae1acc4c6800f1312094c4c388d7130a001c4c8818d131a0254000898105ee0a6c221820b05d6263c16d88170a8e016c0e287df00ae1eaa007c98b00b21f9c50787d10b6d00360c6898d000226042bf8095026e0b6403a83c10cf628e4237803306460e4402f4007931a262404a8001130224fc003898711ae1acc146880d00f5001e4c6893f0002) (ReplayFast.packedGroup 2 0x4c1897d0002111421d802f131900060008981131a20f40038005001a0a9415387090536262c4c680090002260400185931312077c04a818d03b2138447789870d3e006c007800b049600440c6829b13160a9c125871700ca067c1224011827e00441aa88148023)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88000044000000020009000000000000000084010000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88000044000000020009000000000000000084010000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88000044000000020009000000000000000084010000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 76, 86, 91, 156, 159, 173, 206, 210, 231, 235] 0x88000044000000020009000000000000000084010000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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
