import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1696cb29a)) (leaf 0x1ee2dc59897)) (.fork (leaf 0x1be1842f81f) (leaf 0x13225444885))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1fe37c6785f)) (.fork (leaf 0x1a626c49883) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1a23346588d)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x123816))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15229c43827) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0x1d21e438869) (leaf 0x11c888))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de3ac718ab)) (.fork (leaf 0x11519b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be35c698c7)) (.fork (leaf 0x3043084908a10c21041802) (leaf 0xe8dca252))) (.fork (.fork (leaf 0xba15429815) (leaf 0x4e01c)) (.fork (leaf 0x17e2bc5588f) (leaf 0x13ee764ea)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1857032aa)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1c619431823) (leaf 0x2023fc788ef))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ae2644b817) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c234466891)) (.fork (leaf 0x10a17b) (leaf 0x12681c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023fc778bf)) (.fork (leaf 0x1762b45582b) (leaf 0x130e5a4b2))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ca33462885)) (.fork (leaf 0xe21bc34831) (leaf 0xc6585308))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x2023c474871)) (.fork (leaf 0x1c62ac538a3) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x19623c45883) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xba1340e80d)) (.fork (leaf 0x10f1b3) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 52 7 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 47 [48, 15, 111] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [84, 67, 19] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 65 [66, 67, 69, 73, 97, 1] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(inc h 60 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 120 [116, 128, 56] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a02402803) (leaf 0x152874)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc21742c851) (leaf 0x1822f4588ad))) (.fork (.fork (leaf 0x1621c418829) (leaf 0x400708de1b836068060)) (.fork (leaf 0x1aa2d44c895) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d22a444829) (leaf 0x12c6514a0))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x20230458841)) (.fork (leaf 0xe21bc3384f) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3c47786f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1922a444887) (leaf 0x12b826))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1822c454831) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004004806) (leaf 0x2bd)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xee19c31847) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13e2744d893) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1b635c69853)) (.fork (leaf 0x1fe1fc3d85f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xe218428849) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x17a2b45288d) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x1ea1f43a835) (leaf 0xcd593242))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1fe3e47b877)) (.fork (leaf 0x16a2a452825) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1151dd)) (.fork (leaf 0x15a2344280d) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x16a2cc1a833)) (.fork (leaf 0x16a2944a835) (leaf 0x15b6af55c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 18] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 48 [46, 44, 40] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩⟩,⟨⟨(up h 24 [20, 56, 88] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 4 [3, 8, 12, 20, 36, 68] (by decide)),(start h 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 63 [61, 47, 127] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1706d95b0)) (leaf 0x1ee2dc53897)) (.fork (leaf 0x10aa13) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x820c416811) (leaf 0x2023846e8d1)) (.fork (leaf 0x16a25449885) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1da3446684d)) (.fork (leaf 0x1f21e43a869) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1f23d474879)) (.fork (leaf 0x15229c52829) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x2023045f8bd)) (.fork (leaf 0xf61ac3182b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1f23846c8d7)) (.fork (leaf 0x12e23c44887) (leaf 0xec5d1254))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xc3)) (.fork (leaf 0x1622b454891) (leaf 0x143856)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x158880)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b22644a889) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x2402803002103c0700c010) (leaf 0x1e238468851)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x15a2ac5288d) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ce32463847)) (.fork (leaf 0xfa1e43a855) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19a24446885) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x16e25c1b817)) (.fork (leaf 0x1ea2d459835) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(prev h 54 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 8, 48, 80] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [72, 66, 102] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x154878)) (leaf 0x1762cc5589b)) (.fork (leaf 0x380400610b816028020) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1da3a4728e3)) (.fork (leaf 0x13225c49817) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1762bc568ab) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1ca334648c5)) (.fork (leaf 0x1de1fc3786b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1e23bc74871)) (.fork (leaf 0x1be27c4d88f) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x1f236464899)) (.fork (leaf 0x19226448889) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0x2b0360300590ac15024018) (leaf 0x10a20c02803)) (.fork (leaf 0x1762d459893) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fe3045f89f)) (.fork (leaf 0xf21c434865) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f23a454869)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1ba35469895)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x2023e4788e1)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1d636c668cb)) (.fork (leaf 0xf21dc33837) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x16e2a4538a3) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1c237c6b85f)) (.fork (leaf 0x1a224447889) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x19a32c2684b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 36, 12, 108] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x14f86e)) (leaf 0x17e2dc53837)) (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x19a31446885))) (.fork (.fork (leaf 0xe21041882f) (leaf 0x2023846f8d1)) (.fork (leaf 0x13225449885) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1da3346584d)) (.fork (leaf 0xf21dc3a869) (leaf 0xd45a1340))) (.fork (.fork (leaf 0xd216424845) (leaf 0x2023e47a8e9)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xf61bc35863) (leaf 0xbbd70238))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13a26c4a81d) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ae34c63897)) (.fork (leaf 0x3105209411021441004) (leaf 0xeadce252))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x5b036)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14167b284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x15787e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xea1a432863) (leaf 0xb0559232))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x1d239c718a7)) (.fork (leaf 0x115197) (leaf 0x108e0a412)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e2384688c9)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0xdedb636a))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1fe3dc778df)) (.fork (leaf 0x1d62ec5582b) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1111c5)) (.fork (leaf 0x1e21c434831) (leaf 0xc8589310))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23d4728d5)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1f636c6989b)) (.fork (leaf 0x15a2744688b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x19e23c2780f)) (.fork (leaf 0x16a2cc52895) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(pinD h 54 0 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 56] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 52] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(prev h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0x153876)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xc216428821) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (leaf 0x10b131) (leaf 0x1ca38c51863)) (.fork (leaf 0x1aa2d44a885) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be3446788f)) (.fork (leaf 0xfe1f43d83b) (leaf 0x12589a))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x12d6534a4))))) (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0x400608be1782e058040)) (.fork (leaf 0xfe1c43782f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1c236464899)) (.fork (leaf 0x13222442809) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1822fc5b8af)) (.fork (leaf 0xf21c434867) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1762744d893) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x15a2944682d) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe1e43b857) (leaf 0xcf597242))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1f23dc5b877)) (.fork (leaf 0x16a2b452825) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1c237c6d85f)) (.fork (leaf 0x15e23c4380f) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x19231c24847)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 48 [44, 40, 16] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨(bitC h 23 0 5 (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 71 [67, 87, 7] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x173ee05be)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1c21842f85d) (leaf 0x1622b4548a5))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x400708de1b034050060)) (.fork (leaf 0x13a2644a815) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1da3746684d)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x124898))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x2023e46c879)) (.fork (leaf 0x1d22a453829) (leaf 0x12b64f278))))) (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x2023045f841)) (.fork (leaf 0xe21bc3584f) (leaf 0x11d88a))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x17a2744a81d) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23646b899)) (.fork (leaf 0x18e25c47887) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x73)) (.fork (leaf 0x1822c456831) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x2b5)) (leaf 0x1822f45a89d)) (.fork (leaf 0xd219c31827) (leaf 0x11a884))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x10b121) (leaf 0x1131d1)) (.fork (leaf 0xfe1ec3785f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xc214426849) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1da2b45588d) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1d2344648c7)) (.fork (leaf 0xf21d42a835) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1161f5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c23744e85d)) (.fork (leaf 0x15a27446885) (leaf 0xf6de625a))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x620b414825)) (.fork (leaf 0x1ea2f45a895) (leaf 0x1576a754c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(prev h 55 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [47, 46, 112] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 35 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(start h 2 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 5 (by decide)),(bitC h 39 1 3 (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 100 [99, 104, 116] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [112, 78, 46] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x181efc5f6)) (leaf 0x1f62ec5589b)) (.fork (leaf 0x380400610bc1702c050) (leaf 0x2023e4708d9))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1da394718a5)) (.fork (leaf 0x16e2644b887) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c2344668c9)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x15a2ac5188b) (leaf 0x12fe584ae))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1aa32462845)) (.fork (leaf 0x10716f) (leaf 0xc458123c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23b4748d1)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba36c698cb)) (.fork (leaf 0x19226444809) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x9a11406805)) (.fork (leaf 0x1762dc59833) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xf21a432829) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f63b4758e3)) (.fork (leaf 0x17626c4981b) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb215429845) (leaf 0x4004047f0fc1f03c070080)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d63346584b)) (.fork (leaf 0xfe1dc33837) (leaf 0xd259d244))) (.fork (.fork (leaf 0xae12423807) (leaf 0x1161f7)) (.fork (leaf 0x15e2a453827) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fe3846f85f)) (.fork (leaf 0x1a62cc4a893) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x1fe37c3f85f)) (.fork (leaf 0x17e2dc59837) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(prev h 59 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 98 [100, 106, 34] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(low h 128 [127, 126, 124, 120, 112, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 83 [84, 87, 19] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x16c6d129c)) (leaf 0x17e2dc53897)) (.fork (leaf 0x1be1fc2f857) (leaf 0x13a25446885))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x116a2b)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x19a32c6288d)) (.fork (leaf 0x106a0b) (leaf 0xd3da0246))) (.fork (.fork (leaf 0xb214424847) (leaf 0x1f23dc748d9)) (.fork (leaf 0x16e29c51827) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (leaf 0x9a04406805) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d21c434849) (leaf 0xbb56f238))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63ac718ab)) (.fork (leaf 0x17a2744d895) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1be35c69897)) (.fork (leaf 0x18a29444885) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xea15429815) (leaf 0x5602c)) (.fork (leaf 0x17e2bc5388f) (leaf 0x142854)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x1887092ac)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1c619c31823) (leaf 0x119802))) (.fork (.fork (leaf 0x1660dc19823) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x10d197) (leaf 0x108609264)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e234466891)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x2023fc5f87f)) (.fork (leaf 0x1d62b45582b) (leaf 0x13165b4b4))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x19a31442845)) (.fork (leaf 0x1e21c437831) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e234458871)) (.fork (leaf 0x1c629c51883) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1f636c698cb)) (.fork (leaf 0x19626c4788b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1161b3) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 53 6 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 44] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 2, 38] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(inc h 61 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 89] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 127 [128, 95, 63] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(bitC h 24 1 4 (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0x17a6ed2a4)) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1c21842e859) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1ce39471863)) (.fork (leaf 0x1aa2744a885) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a233c6588f)) (.fork (leaf 0xfe1f43d86b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x12ce524a2))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x400608be1702c050040)) (.fork (leaf 0x1de1c437867) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23646a899)) (.fork (leaf 0x15226444885) (leaf 0xefdd8256))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1e230458831) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x63e)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xce18c23827) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b634c49853)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x17a2b45282d) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x10a175) (leaf 0xce595242))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16a2b452885) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1fe3846f8db)) (.fork (leaf 0x15a2744680d) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1ea2d44a835) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 48 [46, 44, 112] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 88 [96, 120, 24] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(finish h)⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1736df2a0)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xc217c2e851) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023846c861)) (.fork (leaf 0x16a2744c895) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1da3346284d)) (.fork (leaf 0x1f21e434859) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x2023e4748d9)) (.fork (leaf 0x1d22c4548a7) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x2023045f8b1)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ba2744a88d) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1f23646b8c9)) (.fork (leaf 0x12e23c43883) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x6604c)) (.fork (leaf 0x1622b454831) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x18ff182b0)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xee1a433863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x10e1d1)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x15a2ac5282d) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x38c3986b0ce19031c61086)) (.fork (leaf 0x1ea1f43c875) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x16a2b4548a5) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c23746a89d)) (.fork (leaf 0x19a2744888d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xc21741081d)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 55 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 48 [47, 46, 40] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 112 [108, 128, 48] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(inc h 63 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 99 [100, 97, 103, 107, 115, 67] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1816fb2a8)) (leaf 0x1762cc5583b)) (.fork (leaf 0x380400610bc17028020) (leaf 0x1f23a46c8c9))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1d2394718a5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1ec3583b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x10ea1b)) (.fork (leaf 0x15e2b45582b) (leaf 0x12f6574ac))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x19a32462845)) (.fork (leaf 0x1de1fc37867) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1e23bc68871)) (.fork (leaf 0x1be27c4b88f) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f23644c859)) (.fork (leaf 0x1922a44c889) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x11221404805)) (.fork (leaf 0x1762dc598a3) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe21a432829) (leaf 0xb85692d0))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1161e9)) (.fork (leaf 0x1b62744d81b) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1aa34c62895)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x2023e4708c1)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x1b63346584b)) (.fork (leaf 0x1ee1e43b837) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x112a23)) (.fork (leaf 0x16e2bc548a7) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c237c6785f)) (.fork (leaf 0x1a625c4a893) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x1ae34c2b853)) (.fork (leaf 0x17e2dc59897) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 59 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 120 [119, 104, 56] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x16fed829e)) (leaf 0x17e2dc4b837)) (.fork (leaf 0x10815f) (leaf 0x1d232454889))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023846e8d9)) (.fork (leaf 0x13a25449885) (leaf 0xfddf425e)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1a23346288d)) (.fork (leaf 0x1f21e43b875) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023e47a879)) (.fork (leaf 0x15229c52889) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1171bf)) (.fork (leaf 0xde1ac3182b) (leaf 0xbc571238))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13a26c4681d) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x12a824))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x60040)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x18c7112ae)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xea19431845) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1b22644b895) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1c234464851)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1da2c4568ab) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1ae32463887)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x120890))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19a2b44688b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1a624c29813)) (.fork (leaf 0x1ea2d459895) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(inc h 54 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(bitC h 30 1 5 (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05406805) (leaf 0x17def42a6)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1c21842c821) (leaf 0x1fe3ec5f8bb))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ce38c51863)) (.fork (leaf 0x13225c49887) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be33c6588f)) (.fork (leaf 0xfa1ec3585b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x10714b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x12de544a6))))) (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0x1de1c43784f) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x114a27)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1f23846c859)) (.fork (leaf 0x19222442809) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x1201c02803)) (.fork (leaf 0x16e2d459833) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1822fc5b83f)) (.fork (leaf 0xf21a433849) (leaf 0x11b886))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f23a4648a9)) (.fork (leaf 0x1762744d88b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1ba354698c5)) (.fork (leaf 0x1fe1fc3783f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023fc788c1)) (.fork (leaf 0x1da2f45682d) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1d633c668cb)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x122894))) (.fork (.fork (leaf 0xca13422805) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15a29442825) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x12223c46889) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0x10c15d) (leaf 0xe21a428849)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 34] (by decide)),(inc h 58 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 48 [44, 16, 112] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c03803) (leaf 0x176ee62a2)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xc217c28821) (leaf 0x1e23a4588a9))) (.fork (.fork (leaf 0x16210418829) (leaf 0x400708de1b836050060)) (.fork (leaf 0x1aa2644a885) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1d22a452889) (leaf 0x12be5049e))))) (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1822f458841)) (.fork (leaf 0x1de1c43786b) (leaf 0xbed7623a))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1f23846c8d5)) (.fork (leaf 0x13222443885) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x7c078)) (.fork (leaf 0x1822c454891) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x2b9)) (leaf 0x17a2d45689d)) (.fork (leaf 0xde19c31847) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23a4728a9)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1b635469853)) (.fork (leaf 0x1fe1fc3d86f) (leaf 0x12789e))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1da2f4588ad) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x1d2364688c9)) (.fork (leaf 0xfa1d432835) (leaf 0x121892))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x16a2a452885) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13a2344280d) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xe21a418829)) (.fork (leaf 0x1ea2f45a835) (leaf 0x157ea854e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [3, 9, 17] (by decide)),(inc h 56 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 48 [47, 40, 16] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 88] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(up h 96 [94, 88, 32] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 88 [84, 96, 72] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(start h 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 63 [61, 55, 127] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(up h 100 [104, 108, 116] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x1558fa)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1c619c32863) (leaf 0x2023fc708df))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea394718a5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1a233464891)) (.fork (leaf 0x104a07) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023fc7b87f)) (.fork (leaf 0x1762b45588b) (leaf 0x1306594b0))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ca354668c5)) (.fork (leaf 0x10a16f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x2023c476871)) (.fork (leaf 0x1c62ac528a3) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba36c6989b)) (.fork (leaf 0x15623c4688b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x11e21c07807)) (.fork (leaf 0x1762cc51893) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xf21c434849) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x14622c42883) (leaf 0x129822))) (.fork (.fork (leaf 0xb215429815) (leaf 0x42004)) (.fork (leaf 0x1622bc5388f) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d636c6584b)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1a625c49883) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x1ce38c33863)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x14d8ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 127 [128, 123, 63] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 120 [118, 128, 56] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 89 [93, 81, 73] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x14e86c)) (leaf 0x16e2cc4b837)) (.fork (leaf 0x1be1fc2f85b) (leaf 0x15229444885))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe37c4f85f)) (.fork (leaf 0x1a62cc4d893) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1a23346584d)) (.fork (leaf 0x104177) (leaf 0x123896))) (.fork (.fork (leaf 0xb212423845) (leaf 0x2023e47b879)) (.fork (leaf 0x1ce2a453827) (leaf 0x128649490))))) (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xe21a424829) (leaf 0xbad6e238))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f63ac718cb)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x117183) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xea15429845) (leaf 0x54028)) (.fork (leaf 0x1de2bc5588f) (leaf 0x13f6774ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1568fc)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1c61ac33863) (leaf 0x2023fc7c8f7))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1de3a4738e3)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c234466851)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x12689c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023fc7787f)) (.fork (leaf 0x1d62b45588b) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1ca33462845)) (.fork (leaf 0xe21bc28831) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1e23a468871)) (.fork (leaf 0x1c62cc538a3) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be36c6989b)) (.fork (leaf 0x15626c4788b) (leaf 0xf3de03be))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x12223c0880f)) (.fork (leaf 0x1141b3) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(pinD h 53 0 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [127, 79, 47] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 44] (by decide)),(up h 124 [123, 128, 60] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(bitC h 0 1 5 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 127 [128, 119, 63] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03402803) (leaf 0x1528f4)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc21742c821) (leaf 0x2023c4608b1))) (.fork (.fork (leaf 0xe210418811) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x16a2744a885) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xe21bc3382f) (leaf 0xc057923a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1b235464899)) (.fork (leaf 0x15224444885) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1e22c454831) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002403004) (leaf 0x2bf)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xee19c31827) (leaf 0xb55632c4))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d2394648a9)) (.fork (leaf 0x17627c4e89b) (leaf 0x10c611420)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1ae34c49853)) (.fork (leaf 0xfe1dc3785f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xe214424811) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1da2f4568a5) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2a452885) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ea2d452835) (leaf 0x14a864)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 34] (by decide)),(pinD h 57 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 48 [46, 44, 16] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩⟩,⟨⟨(up h 24 [32, 8, 56] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 88 [84, 120, 24] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 12, 20, 68] (by decide)),(start h 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1508f0)) (leaf 0x16e29c4b837)) (.fork (leaf 0xc217c2e859) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x2023846e861)) (.fork (leaf 0x13a2644a885) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ba3346288d)) (.fork (leaf 0x1f21e43a859) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1f23d46c879)) (.fork (leaf 0x1622a453889) (leaf 0x12a64d498))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822fc5e841)) (.fork (leaf 0xd618c2582b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17a2744a88d) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1c23646b899)) (.fork (leaf 0x14e23c44887) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x64048)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1438d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x158900)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xde1a433863) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f23c4748e7)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x2402802002103c0700c010) (leaf 0x3a03c0688ce19832048050)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x1da2b4558a5) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x19231c43847)) (.fork (leaf 0xfa1e43a835) (leaf 0xca58d240))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e83f07a8f21c83505a074)) (.fork (leaf 0x15a29451885) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x15a2744888d) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17a2d452895) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 48 [47, 46, 44] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 112 [110, 128, 48] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 96 [95, 94, 32] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(pinD h 63 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 8, 32, 80] (by decide)),(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1548f8)) (leaf 0x1f62ec598ab)) (.fork (leaf 0x380400610bc16028020) (leaf 0x1c2364688c9))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x16e27c4c897) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c2344678cd)) (.fork (leaf 0x1f61f43d83b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1d62bc568ab) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x19a32462885)) (.fork (leaf 0xfe1bc3384f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x2023c477871)) (.fork (leaf 0x17e27c4b88f) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x1b23244c859)) (.fork (leaf 0x1922a448889) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x105159) (leaf 0x9211404805)) (.fork (leaf 0x1762d459833) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1fe3045f83f)) (.fork (leaf 0xe21a432849) (leaf 0xb8569236))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3d03e0780e91cc39064068)) (.fork (leaf 0x1762744d81b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea354698c5)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x2023e4788c1)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b63346588b)) (.fork (leaf 0xf21dc2b837) (leaf 0xd159b244))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x10d1f7)) (.fork (leaf 0x15229c51827) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x340580a012223044010) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1aa34c2a853)) (.fork (leaf 0x17e2dc598a7) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 120 [119, 128, 56] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 2 (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 95 [96, 127, 31] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 116 [115, 114, 120, 124, 100, 52] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x14f8ee)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0x1b23244c889))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1c237c68861)) (.fork (leaf 0x16a2644a893) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1da344668c5)) (.fork (leaf 0xf21dc3a859) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x19216424845) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1131a7) (leaf 0x12964b494))))) (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1101bf)) (.fork (leaf 0xde1ac3184b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ba2744d88d) (leaf 0x11361f43c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ee35c69897)) (.fork (leaf 0x3105208c11021441004) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x5d03a)) (.fork (leaf 0x1622bc568a9) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1578fe)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd219431825) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1de39c718a7)) (.fork (leaf 0x13225c4a889) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c234464891)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x1622b45588d) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x19e32463847)) (.fork (leaf 0x1e21c428831) (leaf 0x120810))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19a2744688b) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x3a06c0a813)) (.fork (leaf 0x16a2cc52835) (leaf 0x153ea053e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 100] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09404805) (leaf 0x1538f6)) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1c21842c851) (leaf 0x1822fc5e8bb))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1d639c71863)) (.fork (leaf 0x13e2644b893) (leaf 0x104e02262)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de3446788f)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x2941a82d04e09812c2100a) (leaf 0x1fe3ec758db)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1de1fc3886f) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3dc3f8780ef1d43986706e)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1f23846c899)) (.fork (leaf 0x1922a444885) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x16e2d459893) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xe21a433849) (leaf 0x11b806))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e23a454869)) (.fork (leaf 0x13a26c4981b) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b235469895)) (.fork (leaf 0x1fe1fc3785f) (leaf 0x128820))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023fc788e1)) (.fork (leaf 0x1da2f45688d) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b633c668cb)) (.fork (leaf 0xfe1e43b837) (leaf 0x122814))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ca2b452885) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x15e27c4780f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2b83703005d0b41502601c) (leaf 0xc216428849)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 34] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 48 [44, 40, 112] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 5] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 14, 110] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x151872)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xc217c2c821) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xe210418829) (leaf 0x400708de1b834050060)) (.fork (leaf 0x16a2644a885) (leaf 0x1015fb260)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23a46c879)) (.fork (leaf 0x1622a452889) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x2023045e8b1)) (.fork (leaf 0xe21bc3582f) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1ba2744681d) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1c23646a8c9)) (.fork (leaf 0x18e29c47887) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xf3)) (.fork (leaf 0x1e22c456831) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x2b7)) (leaf 0x1822f45689d)) (.fork (leaf 0xee1bc33863) (leaf 0xb3d60234))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1d239c648a9)) (.fork (leaf 0x3605009912c25044018) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1ec3783f) (leaf 0x12781e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x15a2ac4682d) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1d232463849)) (.fork (leaf 0xfa1d432855) (leaf 0x121812))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x15a2a452825) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ba3546689d)) (.fork (leaf 0x19a27446885) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x15229c14827)) (.fork (leaf 0x17a2d44a835) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(start h 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 100 [99, 116, 36] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x15587a)) (leaf 0x1762ac4d83b)) (.fork (leaf 0x2003085e0b816028020) (leaf 0x1c237c6e8db))) (.fork (.fork (leaf 0x1660d419813) (leaf 0x1ea394718c5)) (.fork (leaf 0x1ae2644b887) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1e2344668c9)) (.fork (leaf 0x10317b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x15a2ac5182b) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x19231442845)) (.fork (leaf 0x108a0f) (leaf 0xc4581300))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1e23b474871)) (.fork (leaf 0x1c629c528a3) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x1f63746d8d3)) (.fork (leaf 0x13623c4688b) (leaf 0x12c828))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x6a0940a805)) (.fork (leaf 0x16e2cc51833) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xd219424829) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1da3ac718cb)) (.fork (leaf 0x17626c4581b) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1be3646b8d3)) (.fork (leaf 0x14621c42883) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x116201)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x19a32c4584b)) (.fork (leaf 0xfe1dc2b837) (leaf 0xd259d338))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1181f7)) (.fork (leaf 0x16e2a453887) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1c237c4f85f)) (.fork (leaf 0x1a626c4b893) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x1ca38c32863)) (.fork (leaf 0x16e2cc53897) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 89] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(bitC h 63 1 4 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x16ced229c)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1be1fc2f81f) (leaf 0x15a29446885))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023846f8d9)) (.fork (leaf 0x13a2644a893) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ba3346588d)) (.fork (leaf 0x108177) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xb214424845) (leaf 0x1f23dc74879)) (.fork (leaf 0x1ce2dc53827) (leaf 0x128e4a492))))) (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xf21a424829) (leaf 0xbb56f2dc))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d638c658ab)) (.fork (leaf 0x1ba2744d895) (leaf 0x112e1e26a)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1ee35c698c7)) (.fork (leaf 0x3105209411822042804) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x5a034)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1428d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x188f0a2ac)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1c61ac31823) (leaf 0x119882))) (.fork (.fork (leaf 0x760cc11813) (leaf 0x1d239c718c7)) (.fork (leaf 0x114197) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x1e234466851)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1762ac5182b) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xe21a428831) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1c62cc558a3) (leaf 0x11e635468)))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0x1b634c6589b)) (.fork (leaf 0x13a23445885) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x15e23c1780f)) (.fork (leaf 0x17a2d459895) (leaf 0x15369f53c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 53 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 47 [63, 15, 111] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(inc h 61 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 9] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(prev h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x17aeee2a4)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1c21842e821) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x1d639471863)) (.fork (leaf 0x1aa2d44e895) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a233c6388f)) (.fork (leaf 0xfe1f43d85b) (leaf 0x12581a))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x400608be1782e050040)) (.fork (leaf 0xfe1c43784f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1f23846c8c9)) (.fork (leaf 0x19226444885) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1822fc5d83f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb65652c8))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f23c4748a9)) (.fork (leaf 0x13a26c4988b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xe218428811) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1da2b45288d) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x360680c918c31044048)) (.fork (leaf 0xfe1e43b867) (leaf 0xced96242))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x15e23c4580f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 48 [46, 16, 112] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 95 [96, 93, 31] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x173ee02a0)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xc217c2e821) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x1aa2744c895) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1da3746688d)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x124818))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x2023e474879)) (.fork (leaf 0x1d22a453889) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1822fc58841)) (.fork (leaf 0xfe1c43786b) (leaf 0x11d80a))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1da394668ad)) (.fork (leaf 0x13a2544681d) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b235c64899)) (.fork (leaf 0x14e25c47887) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x70060)) (.fork (leaf 0x1e2304588ad) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x2b3)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xd219c31847) (leaf 0x11a804))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x108121) (leaf 0x1121d1)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1da2f4568ab) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1151c7)) (.fork (leaf 0xf21d432835) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1141f5)) (.fork (leaf 0x15a2a452885) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1c23746689d)) (.fork (leaf 0x19a2b44888d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1c628c31823)) (.fork (leaf 0x17a2d452835) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(inc h 55 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 48 [47, 46, 16] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(start h 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 3 (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x181efc2a8)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x380400610bc1702c020) (leaf 0x1c2374688cd))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x13e2644b817) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1e2384688cf)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x110a1f)) (.fork (leaf 0x1762b4558a3) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1ca354648c5)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023c4768e9)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x1be3746d8d3)) (.fork (leaf 0x15226444809) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x3a05406805)) (.fork (leaf 0x1762dc59893) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xf21a432849) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1de3b4758e3)) (.fork (leaf 0x17627c4d81b) (leaf 0x10f617268)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1ea35469895)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x2023c4708c1)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d63346588b)) (.fork (leaf 0xfe1dc33857) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1141f7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fe3846f89f)) (.fork (leaf 0x1a626c4a893) (leaf 0xfadee3da))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x1b634c2d853)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 59 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1706d929e)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x10915f) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c23746c861)) (.fork (leaf 0x16a2744a893) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1da3446688d)) (.fork (leaf 0x1f21e43b859) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23d4748d9)) (.fork (leaf 0x1d22a4538a5) (leaf 0x129e4c496))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x118a2f)) (.fork (leaf 0xf61ac3184b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17a2744d81d) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1c23646b8c9)) (.fork (leaf 0x11e22443883) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x43)) (.fork (leaf 0x1822c4568a9) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x18c711620)) (leaf 0x1822f45d89d)) (.fork (leaf 0xea19431825) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1b22644b889) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x1e238468891)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x17a2b4558a5) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1ae32463847)) (.fork (leaf 0xfa1e43a865) (leaf 0xc958b240))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23d45a875)) (.fork (leaf 0x15229451885) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1c23746d89d)) (.fork (leaf 0x13a24446885) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13a2540e815)) (.fork (leaf 0x16a2cc4a835) (leaf 0x1546a1540)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(inc h 54 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 112 [110, 108, 48] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(prev h 62 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(up h 104 [112, 120, 72] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x17e6f52a6)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1c218428821) (leaf 0x2023fc608bf))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1d638c51863)) (.fork (leaf 0x16e2644b893) (leaf 0x105603404)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de37c6788f)) (.fork (leaf 0xfa1ec3583b) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x10914b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1aa334648c5)) (.fork (leaf 0x1de1c43782f) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1181ef)) (.fork (leaf 0x17e27c4d88f) (leaf 0x119e2c26e)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1c23644c859)) (.fork (leaf 0x15226448889) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x2a04c02803)) (.fork (leaf 0x1762d4598a3) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fe3045f8af)) (.fork (leaf 0xf21a433829) (leaf 0xb7567236))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f23a464869)) (.fork (leaf 0x1b62744d88b) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x2023fc708c1)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x19e3346584b)) (.fork (leaf 0xf21dc33857) (leaf 0xd0599244))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x15e2a4538a3) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1a22444788d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xf21a42c849)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(inc h 58 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 48 [40, 16, 112] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c05803) (leaf 0x1776e72a2)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1c21842f821) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xe20c414811) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13225442815) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1d22c454889) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x2023045e841)) (.fork (leaf 0xfe1c437867) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fe3c4778af)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11662526c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23646a899)) (.fork (leaf 0x15226444887) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x7f07e)) (.fork (leaf 0x1e2304588a9) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2bb)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xde19c31827) (leaf 0xb45612c0))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x10be10266)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1aa34c49853)) (.fork (leaf 0xfe1ec2f83f) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1da2c45688d) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0b807) (leaf 0x1d236464849)) (.fork (leaf 0xfa1d42a835) (leaf 0xccd92242))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x19a2b446885) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1ba1f43085d) (leaf 0x1762ac1d82b)) (.fork (leaf 0x1ea2d452895) (leaf 0x15aeae55a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 17] (by decide)),(inc h 56 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 48 [47, 16, 112] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [20, 8, 56] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 96 [94, 128, 32] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(start h 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 43, 75] (by decide)),(up h 100 [108, 116, 36] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 110] (by decide)),(cycle h [21, 29, 85, 93] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x184f022aa)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1c61ac32863) (leaf 0x2023e4788e9))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ca38c628a5)) (.fork (leaf 0x16e2644b817) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1e2384688cd)) (.fork (leaf 0x10817b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023fc778df)) (.fork (leaf 0x1d62ec568ab) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1aa33462885)) (.fork (leaf 0x10c16f) (leaf 0xc5d84306))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1e23b468871)) (.fork (leaf 0x1c62cc528a3) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0x1be36c698cb)) (.fork (leaf 0x13623c45883) (leaf 0xf35df258))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x11e22c0780b)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xf21c434829) (leaf 0x11c808))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f63bc758e3)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1b235c69897)) (.fork (leaf 0x14621441803) (leaf 0x1298a2))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x4c018)) (.fork (leaf 0x15e2ac5388f) (leaf 0x13e6754e8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1da344668cb)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1f23dc7a879)) (.fork (leaf 0x16e2a453827) (leaf 0x127e48276)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x1a62cc4b893) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x1d638c35863)) (.fork (leaf 0x16e2cc53837) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(inc h 60 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 120 [118, 104, 56] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 34 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8a61148d5c807b00f413dc27704f700fc13dcd5704f7356413dcd4104f7350c13dc27b053f33d414fcd11053f0a5414fcd390537349c14dcbd31a510a5668b8d2284f7350c13dcd4104f733ac13dcbcf19d900fe13b803f807e33ea13bc27704f70a3c672427784ee09ee13c8cd484ef09d413bc27b198900f6089803c84eb044c13ac2771965044e0898275844a327a089c27502270594089c27302273224089cc8b022731fc089cc81022731c4089cc5d0227315c089cbb518b100f601e811384ee044e13d8113807e044e147811384f2044e69f81139a2e044e69181139a7a044e69481139a4e044e6598113998a044e66a811399ca044e67d81139a22044e67a811399ee044e675811399da044e671811399a6044e66181139962044e65481139956044e08982958d062e0201fc03f052b0a3c673403f807e0a5613c8cd6807f09ec01fc03f198d09ee13b827b852a32da13bc27704f70894650427784ea09de13d8c8e84eb059413ac27718e505966358165844631b201ec03d02cb345c692403d84ea00f614a803d807e00f6147803d84f200f6112803d84ee00f6689803d9a2a00f6680803d9a0600f60b2803d994200f665b803d998e00f666b803d99ce00f667c803d99f600f6676803d99ca00f666a803d998a00f6659803d993e00f601e829b98e60a6e644829b99020a6e3258b7e807b31ac01ec03d18d9059613d816584ee05966468165991e0596640816598e605960b28c6c84eb09d414dc28f053709e414dc03f05370a5414dc225053709ec14dc277053709cc14dccfd053733fc14dcceb0537339c14dccd70537331c14dccb5053732dc14dcca90537328414dcc8d0537323c14dcc7f053731d414dc0270537315c62e4295844a0a5614a8ca2844b325c112c225193109d6147827584ea33a2147ccdb051f000c66e427584f209d613a8cd884f3332c13cc227199909d601f827584ea332201fc29f007f0a5401fccb9007f32ec01fcca9007f328c01fcc97007f00fc64c427584ea09e614f8cbc84eb09e413ac275194d09e6147827984f23252147c29b051f0a3c63e429b85420a6e14d8c688543418c150d06118a90a7e13a829f852a329213ac27904eb09d46494279851e09e613c8c7a851f0a6c147c28f18cd0a6e830829ba0be314a14ac275052b09ec648427584f209d613a8c7884f30a3c13cc27918c90a3e82f828fa0ba314213dc27504f709dc63b427584f209d613a8c6284f3417413cd05b189d09de13a827784e6318213ad05b04eb41646264273a0b209ce82b8c4a84df09bc80f4271a03a09be5cc901a8017002c770426d80163b7a135c00b1db909a60058eda84cf3b64005cb8f1da90026004800b97fe002a12ec00904bb2ff400540078012001e5fd800a800b0014003cbf7000d0936002824d97ea001a123c005048f2fcc00342438012090e5eb800a80070014001cbcd000d000600080039792000a11dc00104772f1c0014229800208a65e28002844f0004113cbc3000508960008225977e000a111c00104472ef40014221973608865c88baa843f2e6410fcb8f175108765c8821d97362e9a108cb8f04232e645d24209949e002a103ca4d0015080e524800a8403291400541ff947e002a0feca39001507ee4de800683f326e400341f79316001a0f3c987000d07964bf800683c725c400341e192da001a0efc96b000d07764b38006837b001c0dec963000906e600381b992c200120d9c0070367257c00241ab800e06ae4ad800483531e1400141a18d86002a0cfc6bf0015066e35d800a832f1abc00141958d5a000a0c9c603000d06162ff8006830317ec003417f8bea001a0b5c00302d717ac0004169800605a62f4800082cf165c00141658b22000a0b1c49100110586246800882bf122c004415d891200220adc46500110566231800882ab1184004415188be00220a7c45d0011052622d8008828f1164004414388ae00220a0c455001104fe2298008827b113c004413b889a002209cc449001104de0048137888e002a09ac009026b11140054133801204ce220800a82630f1c002412b878a001208fc3c1000904761df800482370ef400241198776001208bc3b5000904561cd800482230e640024101872e001207ec395000903d61c9800481d70e4400240e5871a0012071c38b0009037e1c4800481ab0e1400240c18702001205fc37f000902f61be800481770dec00240b9800a02e61ba8006816f001405bc373000d02d600280b586e2001a059c00501670dbc00340b1800a02c61b68006815f0d3400040ad86960002055c347000102a61008000814f07fc00040a583fa0002051c1f7000102860b58008813f05a4004409d82ce002204dc165001102660b18008812f0584004408d82be0022043c15b0011021609e8000810704dc0004081826a000203ec131000101e605f800480ef02f4002407581760012039c0b7000901c605a800480df02cc002406d81620012035c0af000901a6056800080cf0004033c0a70005018e0008063814a000a02bc00100af028c001404f8002013e0508002809b0004026c09f0005012e000804b813a000a024c0010093026c001404780ea0002022c0730001010e0388000808301bc000403f80da000201ec04d000100be02480008053010c000402380820002010c03f0001) (q (ReplayFast.packedGroup 6 0x14e60458124850b2e24142c24105090cd619a8b94857b0af45c34537812e14de0e68537858a2e2a299c1b5043d14b63548b808a572dfc295c5b50a5726c4329451b8a3614ae29b8b9e8a372cc428dc533171514665ce851994ce14661d48b248a2b2c945ce44f5875213d627a8b9c8a1f2df4287c06d0a1f01dc019412d825a2e02285c65d16fd141e2da8b7e8a0b01b4282c0770a0b0b4c5bf40c18182141608c850380da0842280cb890a030a0c280c7b30a0309045c544ff963a2e72141c283171113f643584fd90ca13f65c484fd971613f6120828289c729ac271ca6709c314645ce44d98daa2e0a26bcb8909af01c426bc06b050513563d384d58f5a12fe1528b8a897b2e5425ec2eb066912e65c184b9830e12e60c584b996fa12de2d28722896b1e5c45644b3973e12ce5b484b395be12ce4358b5e89630f742a2437f89aa0dfe1bf8b9c895f2e54257c359095b0b8419a44ab973a12ae5328b1c894b048c5c0431186222e4a24ecb81093b1a9424ecc110d51124e54d849395320882248c4d3092313543f3428185022e22247caa3091f2a94110448d97021236213848d843a123633486a4876b1bc41da448b971a122e5bb848b8f2e228a244c4d30a95121e459858688f72e2423dc2d104fd05f60be847b8dc22e0a0c1c6230fcd05c60b88183830610f2232c25508cb2b3c3f344638c46118e36e87ee84ff09fc5c44035806a2df222cc4591f2d118622c8f9488af115c7f7445f88b23e6222ec4591f35116e22b8ff088b33e4422cc24d1f25115e7f5845784ba3fb21e9c73f07a5100e2018fae88ab100c7d6445388063ec2228c4031f650ffe7e083ff87fe3f0a227d009089f12ac805444d90be1136432844d90ce11365c4844d973e1136275827e889709645c34449879611265b48449973e111e2938546888b0f2c222c5270a99110e5b78443973e110e294854a88830934108443f800e114221ec49f087b125c10f442b90ca22a2214c8431715109e30784278c4e0872143c28717110f9e4ee83e787ce2e52212cb87084b134c12c4423973e108e2b7842387da108e24f821e839307245c141078ce6041e0838b8a8843228c5c6441f97ba133220ccacf0a89103e5b4840f973e1036294854686332e3418ccb7511450c5e18b8b92862b2e4c18ac31506332fb418c440b862a2e4a204c85f115103965c680e596d2039643588a881bf2e7c06fc0df01cb03942b941af8dfe06be0d78b88880f07540fa4405970e1016115826288073ea4201c0051f550e3e3a3838e87db15bc1f6c15d0ae50fae5918b9c87c327441f0c9db0439083e10783e18f422e0a1efcb5d173d0f4e39b8220878f033c1e3c61b078f18541e3c123078b02245be43c396420f0e6218b1c878326c41e0c9b507832e4c1dfc36108610ef626885448777054410f43b993420ee64ca821c876f279410e43b58dfa08821d9ca590767298411043b1855a0ec616482de87532ba41d4cae107532e241d4c4fd173d0e8e23f83a389020e8e5c1839b8b6a1c8a1ccc3dd07330f641cccb810733178c5ca43978a560e5e5988b9e872b07341cac1d5043d0e4e5bf83938c5e0e4e3058658872315d45cf438f8e920e3e0e8838f84420e3e12e821e871b0e9c1c6c3a10421097e12f8b8680bf2dfc02fc05900bf017c1c6cb7d0717186c32943898ae62e7a1c3c8a317190e160a6838391462e321c0cb7307032e340a6431b86362e4a1bfcacf06ff13845c3437da0aa419214ac2951ed10dee14a8f6686f30a547b24377852a3d8a1bac2951ec108ee11d8e1686e708ec70a43718476384a1b7c23b1c210db611d8e0e86d708ec706403d807a367a13dc27b1b110d9613d8d8686c709ec6c2435f84f6360a1aac27b1b0108a61148d66869b08a46b2434b8452358a1a4c2291ac10d1e1148d5e807f00fc6aa4345807e354a13bc2771a6d0d0e13b8d3484eb09d4686433d84ea342a150c2a119e10cee1508cee851f0a3c6704337851e337a13cc27919a10cce13c8cce8227044c6604095812a32ba198c095195908961128c9c865f089464d416582ca31c2195c16518dd09ce1398c5e865309cc62e4325a0ae3122190cb9b15e10c7e5cd87be861b2e64271430b971e0ca2183cb9f060f127c183c4f70ae90c160f18305939a0872131c263170d0c0e5be830380620c0e5d6803285bf22a45c642d38b4a0b4e2db803b80762df2167c7a7059f0b14167c4eb171109265c582498a5209260e6824984920a9a162c7a7058b1ecc160c28517110afe5c382bf90ba0af636a87e68573298459242b7819e0ade06582b78ca60ade2d38b7c856310c4158c0df08690abe37982af8e060882155cb9305570b84155c35906210a7e24e829f894a087a14acf5d052b00047af423b9c1208ee11d8e0a807f09dc01fcd3b007f00fc14a427784ea09de13b829e807f09dc01fc03f1a2109d6150827584ea33ca13bc27504ef09dc67b42a199d60a8667680cf819e0a865c082a18c322dfa067c0cf05432df4150c61f16fd0a7e687829f9a2e348213ac275053f0a3c671427584ea0a7e13c8cd284eb044c13ac2751985044e04a8113822632c204acca9012b32ac048c09501232e04048c5dd01232df4048403d84f600f601e8d8a84f735f413dc2431afd00f601e827b9ada35ea01ec229007b00f46b442299ab6) (ReplayFast.packedGroup 6 0x2e1a361c7eb170d1b0648e8b948d7f002454446bd91ca2e4a1cec24d073915c62b88b9e8aef15dc5cf4007800e290212dc25b170d0c861d483208d771ca45c145218a422e7228fc51f17390f0e1e18b9c8d732c845ce42dd85ba2e3235bc72517051ad63958b828d671c8c5c146b18e4e2e0a351c6a317011a7e34f8b808d4f1a9c5c04127824e2e02329c65316fd19663f38b86825304a45c0433986722e52092c125170117ce32c8b7e807300e45be403180622df2113c2270be51abe4718b928d5b23845c9438f83b60e3a2d4c2310b531ee45c4451b8b522dfa1cbc51b072f0e5c5c546ab848e25e227acaa909eb2a9c5d143a9875213d2354cb870d53185415f446784ba119a350c3d90d3b0d74218469b8e7e1a6e547877a8d2f1e9c280416582ca32122fbc5f71c351a562fb8e1c8d2717dc70f46919cea39e2347ce751cf51a3674e8ea08d173a7475142b5856a3ac2344c2b51d6517d62fa8f8a8d0f17d47c445f18be23eea341c5f11f7117be2f78fe68bdb17b47fb45eb8bd63ffa2dec5bd204916fe2df902c8d0317dc710467f8bee388a33dce751cf919e673a8e7e8cef39d4740466d9d3a3a92332ce9d1d4d198e74e8ea88cc30ad475a465f856a3ada32ec5f51f19196e2fa8f8e8caf17c47de46558be23efa326c5ef1fd1191e2f68ff88c8b17ac800463d8bee389231dc2b51d7117362e69040807f00fc6cd46378b7a409a31ac5bf205d00f601e8db887370e6c5c144ed8e8a13b639d8220875313b41d4c3a9173918b60e9862d80fe07d2315c5290a9518a65ce862993562c8a152c5650549189e1bf862789a62c72312cb870c4b034412f451d8a3a2e720cdcb8303371c940cdc19b0e45187e4d98b7e8c332e0c30cca670c331e7c391461195be145212ccb8704b3033c12cc61304b317ec12c460f8b4a2df2306c5af0c1b167c5d1460983062e1a302cbe10fe10efe0a683be8c071b74301c6d50c071b84301cb7d0c0702240fa4601973e18062948b8a8bff031c10845fd8cd217f6338821c89271b7c249c6cd092517e611985f88bf7061c5be45f982e609822b9c5270ae50d165be834580620d165d7803686532dfc194c65306531974194c99906532694194c181043909ee07d821084e715a45cf42299a2e347a01ec03d007f09ec01fc03f045335b46bc416582ca08a61398229864a08a66238229988a08a6194822998ae08a65d88c58807f08a401fc03f068b0d0c1a2cd29068b349c1a2c3450bf335042fccbd31a8517de1078e18856b17dc15acb8b056b17e415acb8d056b3ab415ac2b51d5517de2fb85fb973e17ee75685fb91023aaa2fccead0bf30b4475545f79d5a17de1618eaa8beb3e142fac2471f0d17c62f885f5970217d67da85f587d23eda2f8cfb70be30f9c7da45ef9fc617be0038fe48bdb3fd42f6c4811fe517ae7fd85eb80123ff22e6c5cd0bd72e2c2f5d03d0bd70e5c81d45cda07a173628d903a8b7f40a42dfd02b0b7f16fc27ac4f5173d16fe2df85cd8b9a2e72091c43d072102f65c080bd824e02f609180bd979602f621880bd886a02f615880bd817a17ae08f82108bd30ea42f4cadf0711179e77185e7916a3b922f2cefb0bcb3bf42f2c8d30bcb232c5d1400d801a2e822f0c6d50e4517765c485dd81fa177607a827c89b313641d145d7903a2e222e0cb8b0b83217c2e045d389e2148a2e8c0050439173e3d685cf84822e222e6d0290b9b13b481545c982ea17260c6843c8b8f1b543f745c58fde2e1a2e1d04b209917063d384288b7f40a42dfc3a9205516f681085bd86fe408a153c2a7171516ee03c82108b63195c5bf45ad95ce2e222d1c2fd174116865c385a184b2168613185a189be168611782108b3b07bc2cec2530949161e68085878c7e340a242cda1090b1bfc6d14481890212162428587973a161e5378b92879b0f342c3c3d704210be62c38b7c85e30c4c178cbb306350896178822585f22e8204ac225012915fe5c0857f811215fa2cdc3ab086116662d285868a7f2e1c29fc22b0a7d165e5c3859782f20982180cee30603231477242f59df60bd677e82f585ea0c061808ba08b2b08ac13145939702164e1d285938afa164e1088593818e04a22c8c58d0b230f2c2c8c3d50b2315a42c8c2110b1f0e7c219458d886a1636218858d874a15a22c5cb8b0b1708d42c5c0ef055116261b085898afa10c22c2c3dd0a8d160e063858381a215a22c0c62f0b0318f410e457f819612922bec39f0afb0e942b2421596c22e7a107c215041f083c5c6457b94da15ee1068b828abb19545bf42d185a215722bcc3cb0a8915d6067852a867f2e5419fc339067f2ee419f456d90ca15b6435856d971615b61158b888ad7034c2b5c0c90ad30fbc2b4c3f5042109861308b8683071b740c145679706159e2da856794da1c8a1d1c47d07470e8c5c9456581de159607b82108ac72e742b1c9ab0ac70ea4591456197161586151856180f20a9a0ccc1a50333066410f455f970e157e115826085a30b24168c8671715017e329805f80be0b462dc8b9285870b0c168c2d10abf2e342aec86d1711155e04981228a9f265c2a7c9a304390f261e4854f87de10e22a0c1030a83041c108453f82f2098a29ec8730a7b21ac29ecb890a7b066429ec23d050d14ee425853b90ca229a27ac4f50a772bbc5c445399702))) (q (q (ReplayFast.packedGroup 6 0x2e0c399c5a50c311cc6805873195424022397c29d03e91cae21b872b97d610d2394c2e7087d1c9e2a887278ab609f2392c5510e4b156c141444188820872391c15d09991bce03c86f380e609f2200cb8b08030e5c200c7010de50b961728210808327f410e400f8082003e0078ba087f70fec200c40117411c86798872191ea3cba385cf0f0e173c2c385c68f0e151c660628b7c8e2b0e3c379471380e21c4e035827c8e173c9c385cf230e173cfc385cf3b0e171994349c6630d273dd4349cf730d271a4c385c36f0e173f5c33c470389e61382380c85f0e0321ac30046fd81221bf63b481f48df7149437dc52f0df32e7c37cc86517151bde1ae80bc8deb21bc37ac8610c011bce3d386ca8a37053c10f405b80b6146e28d8b7c819b0314066c0cd042117de04f821e86eb0dd47b745f19e363ce22f7cf1b1e6517b67748f00856b3ba47834269856a09a2133c2b504cd117e72385f688bb391c2f8432b865638b222dcdc11bb511666e08de0865f364c6d342a19b2636b2089c11305410a3e14782a084f309e4197c5ef065f17b4197c32f0783117c1e0c45d06bf116c1afc45906bf044c1af434993560f02089c2750691025604a8112867b025419e4229812a08a2378c0950de109e604a82788bdf02542f745ed812a17b2197c095065d117e04a845e88bb025422e445b812a116a22cc09508b10d7e04a835e869302541a44165812a059213ac09504e91a5604a86948c9328144f044bb940a1922208caad0e150cb659b87c082171044085427789760cb2032c4bb00c908a611482768de308a4698469584521bc219ec33d0d2905960b28d2c8227044c69646f182ca34ca34ac1131a6509d608982748b9b1734823467f8cfe411a137d00f04dd19ee808867a8d0f403c33d445188a2401a33cc679200d0dce1b986868cef19dc343469386e63f32348c6771f990a567a282948cdb3d14336468f9e8619b2346cf131e55197e7898f2c8017002c77b46478cbe3bda1b5c64706d5195e32386568c8b191432b468b9c7a395a2f5ce3d1cb108ee6f6823a88af37b42f5403d807a374a1a6c03d1ba10d0e1a1834c84ef09dc22b416582ca3472089c1131a391a26824904c864b315c192468198b20c92229cc5908a5100e201900486e30dc4340468786e23f3a1b7c3711f910db61b7836c8d070dbc7e2468186de3f2a1b6c36d1f8d044e0898d068453044c1144165822605922e6d0390b9919fe81b85cc84df4064137467ba02e09ba138d01504e111467ee84508cf33f6c22843739ef60dca33bcf7906e50a567ad82948cdb3d6414a437b9eae0dea332cf5506f50de67a983788cc73d441bc43779e9e0dda330cf4d06ed0dd67a5837480173b4c005465f9da2002a136cecf04d91976766826c84d73b2413542699d8e09a232dcec504d1099e760826686d73a6c1b546579d320daa1aace9506a90d1e74983468cab3a441a3433b9d1e0cea326ce8d06750ad674482b48c8f39cc33b46459ce219da31ece6f0cf118ee73686788c6f39ac33d46359cd219ea2fbce670d1d17d6732868e84f309e434845f19cc21a4213cce6304f309e472245ef9c9209e613c8e2a8bdb09e4717423b9c0a08ea2f5ce0704750cde70183368b7f380419b43339bfe0cca2decdfd06650cc66fd833088c337e4198432f88c20cba195cdf5065d09e613c832a88c337dc13cc2791bb1117e6ee827984f236fa22ecdc304f309e46d2445b9b5209e613c8d9088b309e46ca43659aee0d921b1cd7506c50d7e22c835e854335c41af427984f20a8222cc2791ae50d366a8834c88af353c1a6434b9a9a0d2a22acd4b06950d2622a8348851f351c1a4427984f20a3a22acd4904f309e4695427584f234ba114c27504510cf619e822884f3346c13cc2791a09059613c8d08812b059404a437da0a20df2192cc450649114e623832484df09bc31a427184e216fa137c26f0c6d09c613885bc88a311443224403880617aa228c4510c8d100e20185ec88a3114422d44038806115a228cfe10c99100e7ef85ee86e70dcc32a437186e2195a1b7c36f0be10db61b6868286e70dcc228437186e2114a1b7c36f08050db61b6845486e70dcc7d3437186e23e921b7c36f1f450db61b68fa086e70dcc22e437186e2117a1b7c36f08b10db61b6846086e73e0c32d43719f0219721b7cf7f0be90db67be868686d7198c31d43558cca197a1a3c66d0cc10cee3458688856b1a3415a423b847618f219bc3730cfd0cce1b8868086630dbc349432f86da1a52195c5f7065737cc1b542a19ade0d52147cd45068d044e08982a084f309e419d411382260a3a13cc32b066d044e089827886570ccc195ccbf06570cc4195cc83065d0c961958325864a316a1d6c3ad0c3f187c5c946ef8a4a151a2c9c39f0b25017e02f8b7e84b3185412c44b982f212e229dc53b1719060e0c18b8689fb0b4427e446388c62e1a28bc8a317190fb628b8b9c869f22945c6422387da2e7a061c00301850006000834e80a3088c028449580121252154c2a917150a8e1518b8a82db090c0b6427d84fa2e222b7c56f173d1b9e4538b8c8dcb22ac5c646e1914a2e3236dc83f17150c4e1898b928da7145c5ce46d196ae2e7a352c6a5170100de01b8b7c806700cc5be46cf964e2e72365c84517151b263f48b868d8f207c5c446c58fda) (ReplayFast.packedGroup 6 0xb0c1d8cb9f076321ac1d8c86507632e241d8c3b1171505760ae876c90d32e24434c4f110d30544160480997262026459880890cf18543614855970221562fe86a49093022c424c3e50949211e0b083ba908b2dd4422c21317191f965c387e589a60982003ca97000d1f8e5bf87e38c261f8e2d2865285d30ba43f1c8b517251ca6798872991f23cba355cb9f0d5715bc355c5710d5705042d4c525043d0e2e26e834c860700cc181c3030717010c5d0434d88e61ca2171cb7f05c716941c5429b915e1aaa056c78d0bdd00a601480ad815a2e8211bc237053716a45c5403d807e00f61a6803d9b7a00f66dd803d807a0a6e6d0829b97b6368a114c2f9045308a414dcd430537350414dc29b05c51e367a3878d8fca3d222dbcf9d0b6f0eb47cf403f807e0d0e6c6834382fa363a17ccb7f05f3320417ccc7f05f31e3417cc5b7170500f66d9803c85c71bc41a141e385c6078e3f18b9283c3078c0f0c1e105f1210e2da865290832e0c420c5a510831b5c359483f89a615123f3c7ad0fcf1f9c5c5483d90ca22b2314cadf0c5120ee5f7851e90730e5c41cc3e50a8d20d61b8883588a220d67eb88359fb220d67e988358f821a0a419cd0110671e046814831872e152a414c35b105320a45ca482f9dc620be1748ee4905b2e4c416c5b7105b1694416c799105b0b845be42a5854a2e2a06dc7810501035e06b80db81b60842414c08b0959208e1f285449043217c456481d8a2613fa091c123173d17ee04985fb8b4a17ee2fd881d8b6a20765c9881d8b4a207234acd170d29207e0398282903b2df440ec0cb103716dc40dc5a510372df440dc2e100611d460b9875090330f742a2402380462e822d8c5810b61204e121843c8d972e2c365c3d30d95203e0b78750901705cc13148098b561ab23efc84b1715155e1f2855688f311e43ef48078312201e0b9843c900b05dc13147d797061f5e3eb86ba90072304003474f82e61d3a400c46d1003139c27047b597161ed611e87b48fff0bcc17847f7a0161fde80487738ee60a7a0eac1d5054d1fd60f68df08fe73bf43f9cbe91df51fbe77187ef85de3b92339cd290ce719cc69347ed9c62392a3f4cda30fd30abc6d047e79bae1f9e1c78dd4880f07d4203c4070fcf073410f47e59e621f965f88f2e8fc73b8c3f1c8bb1dc91f7e237821e8fbb2e1c3eec17908951f4652a87d194ba0882214c7d108510bee77e82fb85f63bea3ebcc0d0d691f4625287d197a604ba3e6c6b50f9b307435846759c9619d23e3c6df0f8f1b3411043239e620c8e1918f2e8ceb17d4326466b8cea19aa157c2af0f8f00242994693856a1a4e79286939e821a4e33286938bda1a4e79086939e7a1a4a335c5410cd719ac3e3c24d04391f067e087c193f23f0a1efc3b707bd1c1e2a084be8d9f2b6c36747058e0e1c123dfcb830f7f0ed43dc47bd81ea0a0a3ddcfc10f773f0c3ddc3f10f770fdc10847058e0a0882250c13b043d08c611884a184561b6a24cc4a10933126410f47b997061ee635d87b998061ada3dbcb8b0f6f08cc3dac1cd054d1ec6343867e8f5f07a415342e39dc60b8e1718ee48f5b375c3d6c1d71ba90b165368736850b0b14142c28517151d265c087498aca04a21e3c3c70e9318545c0474790ca1d1e2b6874797161d1e16482c0896710f4259c29f0965062e3a4818b8e8e08820bec17d0317062c5c347ab8b4a1eae2da87ab96fa1eae3d48b9285e30bc45c947a9972a1ea61ad87628f472e043d1c5d90cdf184c34f46679702199e2e586678d4e199e333866f8cde087218bc5b70ca5038e18b80e381c60c423d0cb9f0f430b0c2b744fd8a0213f627e879b85862e7a276cdd709db13b46ea479997261e661ad8310822b2e1c08acb89022b14c408ac22b022b157c08ac263022b137408ac4df022b066408ac287022b0b0408ac06b022b0454108479585b60e0a3c9cb810f27213c3c9c5fd09391e4630a87918c361e461e28b808f1b31fc3c6c05b19011e2e713878b8b9e38a23c4d00b0f130a7c80447879e621e1e79787878ec21e1e4778ba28c03218c300c8710c01069e6d181a7834e36821a9c3f906a70d4c21c45a39716168e0e685a3847a0aa2179c2f30b451d660e987588f0b01fc5d043b793da0eda3c1c5f30f0303843c0c0d9042114ce0d785328eff17743bfc6f304211df65c1877d8dba1cca3bcc0270ef300b418841b5970606d60da8779828e1de60ad87798d6e1de62db83128eef02bc3bbcb890eef03cc3bbc5650eef17743bbc0a90eeb06b45d047738486123a3b8c1d30ee307343b8cba10ee3087c3b7c1510edf053c3b7c27d0edf0084189476b82e61dae3b5876d8292087a3b5c1730ed70eec1604769824a1d9e0f582a88ec72e543b1c08f0959183e067860f8196183e307865281f334a407cc0f91a4d1d86798876191f63cba17fcefd05ff0bfc77d475f85061d7e0ac8286895b12b45ca475d810e14ca3adcb810eb7024c3adc35901791d6603f81f48eaf066413f47538b021d4e57385d68ea308b4131474f845a09823a6c84d17151d2e234874b88e2087a3a2c70117111d0e5c1874394d20e6a39fca8b04411cf67e0873d80823f0a39dd00b0e77123c8044487890e2df2100c4ff040308041f54739973a1ce64d884aa8e6f0d845c944878b4e121a020c9ff00811cd608a82868e67)) (q (ReplayFast.packedGroup 6 0x204e10586e08bbf21642efcb810b090b265ce82c995be0b265b483ea85870b24161c2c30bbf2e242efc887173d0ece5c483b38f060a0a1d8cb8b07632e7c1d8c52907631edc091406d8ab201b6253806c8197134c065cb9d0197137c065c481019729b4065ca6701970b14065cb9301971334065c21701970814065c1f3019707b4065c1f101970ecc065cb7501972da4065c44901972e7c065c4a701970ec4065c5e30197177c065c39901972e04065cb7d0197151c065c0cb10271564409c12500db10e4036c06d10270e7c10843b384260e0a1d8c4d307632e741d8ca6707630b141d8c481076313341d8c4dd07630b7c1d8c43d07631a6c1d8cb8b076314a41d8c23307631e6c15342df89020b7e1d982df902613320c8c19105bf1b5413142d785ae0b7e10782df87620b7a2a4c5270a930f2c2a4479b85ae1e6e107879b87061e6e372879b985e1e6a478c61516fd0b6616c86e491df0b6437348eb84260e0a474cb7f11d326ac32948e78a762e2a472cbd903e9238e3cf88e38c32238e53388e38dc6238e15787b8914b21641c140f5887a03d609180f581ea15c21f4c3ab07d32e4c1f4c5b516fd0f9e1f383e987d22e0231fc63f1711048604881208eef083c3bbc20b070504861f3812182421a7a3b8c3e70ee30e643b8c3dd0d3d1dbe153876f82620aa23b6cf170edb1fcc78a46f98b021be65c486f991261be60cc82868ddb0f642a240d381a62292374c5270dd314c437c467b87ba15222d4cb810b530f9c42a40e78ade039e2b880e789f216a2053c0a70ee10216042877680db01b40734403880619ea01fc03f1b9d08a601f8dcc836b08a43b641918dda06465be8191832206d63748b86834b06940da401f827e1dba001c003003d045629781148ed704f43b548e18b4a2dfa043c087170d1d1e43587468eff047c3bf48c391862e02460c8c1170122be4578b7e901f203c5c3484990922e02433c867170d1d463a88b86905b16d441648dd8b6a2dfa3a7c74f170d17e62fc8b86900320045ce470b86fe1c2a37ec17d0df9236e2e782a691b30f2c46cc54711b3047421b48d7959a235e4d288d796ca235e53388d795be2ca23e6c7cd17052356278821e8ba3198c2e848d3828e087a39fca910e7d207e78f881f9e42207e40f8f1691a340c4468d0430cfd233e43288b8919b2e34466cb690a75232e5bf88cb8c2a232e2a788428b8b209c2e244958a4a1252464c57111932f942bb48c7971a231e3cf83829187188c461c5db0d3d179e0f185e78bce2e52460c6150d3d22fe2fe88bf8f2622fe35188bf93a2109a45ecb8d117b217c37348bb973a22ee53684fe912f2dfc44bc5b5112d22e65cf88b985860e22314c629173922de10788b784360e0a459ce27116708dc71447578eae2e2224bc497083d207e78a881f8fe617b23dec3f917411abe35e86af98621aba03cc079103d1bde5c086f781261bda358c3b50d6117467b988a284f703c413d43f186f60fc645183f19ee6030e33180c386f2030e3c68f3680830fdc020c3f100830104061c003042102ce07e87bc803f02cc00fc239003f007c061c0ed0187030c2e8c63f0ba317445c448af8c26194a1d7cb9d075f0ebc369407380e608420acc159115f05441c840e796fa039e07680e780ee039e07388af974222be02a803a91570d6c455c47d09990f065cf83c196fa0f0600c83c18d020f0622983c18ad20f0600d8422820f1bc4083c33d020f041c41943739ee60dce7b8837386e60f02454cd291153349c454c673115315045c541079a52041e0838d26914f3f54436c403201900665be80198d02006600c845286c70d8c43648379d0a20de41b8e828e83375c3a0c7411ba9228e7ba88a386e6228e1b788a28fdf08443f7c23504c51ac635b86b198321ac20f1c7ef03c7078c5be48a581920842451cfd70cf11c166d187058e0a36820bfc65302ff05fc2ae46cf94ae1b3a3c5ce270f1738a43c5c78b11471ecc5c548a1802e2df244ec0750581113e809844f889e1a1a44cc5331b41225e5bf88978c2a194a449c6310ba10f5e06783d78c2a0f5e1e383d78f220f5e1eb812c911f2e74447c3a1111f13a4270488d845e22362b48422910b15642a3488387b220fa440c3db09490f5e1eb856490ff033c43fc17d10ff1f8422545d18c8217462e8878090fb2e7443eca6d10fb26c427f487b971621e642f887990ca21e65c4887989d62e7a43bc0cf10ef05f443bc7e104c5021e5c48087845a021e1318087810e0b0243ac69f10eb07ec29643e187c21a8a423c097108d21ce4258873971621ce2948584906b216441ac08917011c2e240870b8a2213fa34ac5250a991a4e38085488b6f1e3c2dbc47f17050f062db83c1a00620d21b8d00306e316dc349436da0060db62db870a868716dc1b842f98b6e0db213cc34304f30be413c435f85f20d7e1a183c084770d0c11dc2f906bd00f601e823a88af00f422b409585f2025219ec2f90679059617c816484eb0be413a436585f21a52150c3430541044e17c8112845308a41b246f185f21bc233bc5b70ced0dce2db837288a3400c228432f86860cba33cd0030cf1100e80184028d2316dc348436f8b6e0dba341c5b70d0521b61a18d968edb0d0c6cc403f807e36d2327c05d0d65187e32785d683f706040fdc1fb04390ebe1d7861e8763) (ReplayFast.packedGroup 6 0x23ac1084251973e0946253841e83bf0eb40efc43903bf0d840efcb9303bf26c45bf406d89ba01b612b806d89be01b6128806d89a601b65ce806d8bbe01b65b4806d973e01b65ba806d8dde01b603681df83be095612a84ad87ba12b61d684ad962a12b65bf84ad936212b61a484ad972612b60a684ad86c212b621c84ad8a8e12b629284ad8aa6188a12acb7504ab0f7412ac3ad04ab2da412acb9f04ab1bbc12ac87704ab1f2c12ac6dd04ab1b7c12acb7d04ab161412ac40f04ab022412ac60304ab0e5c12acb8b04ab0e3c12ac6db04ab2dfc12ac52b04ab266412ac9a504ab2e4c12ac5fd04ab0d8412ac12504ab10e412ac0f10ad1077e26981df973a077e2ef81df96d2077e5cf81df8dde077e03681df84a2077e26f81df89ba077e1bf81df895a077e0ef825591e61fc20efcb8103bf134c0efcb9d03bf177c0efcb7503bf0eb40efcb6903bf2e7c0efc6ef03bf09540efc4dd03bf0e5c0efc54303bf14a40efc55103bf15540efc55303bf23d40efcb8b03bf10e40efc7cf03bf077c45fc361117f0d7445fcb93117f2e5445fc995117f17f445fc8bf11f7170447dc6db11f7024447dc5e311f72e2447dc1f511f7074407347f197021fc62a387f18fe223ee30a8b7e8fe30f9c3f8cb810fe32e7c3f8c6ef0fe31fc447dc6a511f7083c47dc21311f71e6c47dc6e511f7209c47d48f389a623ce5ce88f38bbe23ce5b488f3973e23ce5ba88f3895a23ce37788f380da23ce12888f389be23ce43b88f38f3623ce47a88f38a8e23ce1ec88f3972a23ce5bf88f3933223ce4d288f291f72e7c47dcb8b11f71edc47dc4bf11f703d42a048f5875a23d62a188f58a5223d62a988f5971623d621c88f586c223d61ae88f5972623d65ca88f5934223d64ca879291d7149c475c3cb0a8d1e5615d86e4895b134c256cb9d095b177c256cb69095b2e7c256c6ef095b01b4256cb15095b0944256c4dd095b083c256c79b095b12b43cac1230f2b032c3cac8770f2b1b743cacb7d0f2b0ec43cacb7f0f2b14ac3cac9990f2b26943cacb930f2b1e4c3cac5a90f51048e5cf8123826e048e2928122895b083c256c4d3095b2e74256c5df095b2da4256cb9f095b1bbc256c4ad0f2b151c3cac7010f2b084c37244ad8f3612b626e84ad8a8612b2377c8590ddf21cc5c0406d8dde01b6269806d86fe01b65ce806d80da1e5635c879587521e562ef879596d21e56128879589be1e5626e87958f2a23ae2a188eb879623ae47588f58f3612b609184ad842612b23cac20f0f2b2e743cac6b90f2b0ea43cacb690f2b2e7c3cac5470f2b149c3cac2130f2b1e54475c79b07651e5638086e48ddf1f84377c7db0ddf134c377c37f0ddf01b4377c6b90ddf0ea4377c5df0ddf0944377c4dd0ddf084c377c6ef0f2b0f743cacb810f2b18545bf46ef973a1bbe5b486ef973e1bbe37787958a8e188e10786238f36188e37286238e02032a200c9db0bf9032e5c480cb8582032e0cc80cb8a661aea036c4d300db2e74036c5df00db0b14036c48100db2dcc036cb6900db2e7c036c25100db0954036c4df00db1374036c20f00db032c036cb8100db21cc036c3dd00db01b4200c21308031004266406d89a601b65ce806d8bbe01b65ba806d819601b65c0806d87ba01b6536806d972601b6162806d890201b65b9806d96d201b65cf806d84aa01b626f806d84ae01b6224806d842e01b6102806d83e601b62c2806d899a01b6092806d85c601b2065c8590197083c065c4d301972e74065ca6d01972e4c065c5df01970b14065c48101972dcc065cb6901972e7c065c25101970954065c4df0197095c065c4dd01971334065c43d0197032c311c2130c471004311c3d90c47188c3cacb950f2b02443cac5db0e4b07d4392cb7d0e4b027c019c03b00672ecc0194401889210065b48401973e100621e84018a8e100620087258ab61c962a8872583a21c960fa87258dca1c965bf87258e021c963c883b28c472164311c79516fd12b610784ad8dca12b63cd84ad90be1eda200c44908032da4200cb9f0803103c200c54708031004256c55b095b1544256cb89095b1c94256c2c1095b1e04256c847095b2dfc256c1f5095b1e442f940cb89a6032e5ce80cb8bbe032e5b980cb858a032e5b480cb973e032e24080cb899a032e42c80cb841e032e53680cb9726032e53080cb94b2032e12880cb89be032e12b80cb8322032e22480cb83e6032e06584ad972a12b61ec84ad881e12b625686238a8e188e5c5862396fa188e2ad86238aa2188e1e986238c4623ae20083b28bbf177c475c20f11d523ce5c088f38c2a23ce3c988f3893a23ce5c588f38cd612fa443cb81110f0d84443c3dd110f10ec443c07302511e561f3879587ba2302028c051174101ce08f807381fa01ca3a4c20f0f29177e26985df84a2177e12a85df89be177e12b85df86fe177e42b85df90b2177e42585df8fb6177e5c585df8bbe1d262a18749910e1d260fa8749841e1d2647987498e9223d609488f5852623d647a88fb84261b8247ac53111eb2e7447ac70111eb02cc47ac8f911eb23d45bf48f987d623e61d483b291eb26ac47ac3ad086d23ce10788f3971623ce5c088f3829a23ce08688f38dc223ce1618768910f212c443cb8b110f177c443c543110f2164443c251110f095c443c291110f0a743b44813841e)))) (q (q (ReplayFast.packedGroup 6 0x9165c68245914609161c68245984609165b68245973e09161c08244859f0dfc167c4d30d89091606782458c2a09161ee8245894a09160a68245971a091629482459716091642582458dca091638082459712091642882458a4a09160928245826209161cb82458c3609165be82458c4209163058245848a0b3e5c182cf82f60b3e2a282cf86fe0b3e26982cf899e0b3e23b82cf859e0e3e0cc838f849a0e3e142838f843a0e3e362838f8cfa0e3e3aa86da859f2e24167c525059f133c167c477059f0664167c1f5059f223c167c2c1059f027423c4245971209161ee82458c4209163058245848a0b3e2a282cf8a520b3e5c582cf8a4a0b3e26782cf81e20b3e0cc82ce848b14a4122c525048b0f74122c61b048b2df4122c621048b182c122c245071f1f241c7c54501e32e2c078c13101e30e5c078c4d101e30e3c078c6db01e319f40784245971209163a18245972609161d582459002091621f8245815e09162718245843e09161bf824589a609160658245848a1b121c6c791071b033c1c6c615071b0f741c6c4a5071b20ec1c6c14d071b2e341c6c125071b228c1c6c61b071b2df41c6c38d0d771aec44ec84b0e910e36067838d8c2a0e361ee838d894a0e360a6838d971a0e36463838d90960e3241dc14d10772e3441dc85710771e5c1c246bb97061aee0bd86bb97161aee14e81f4871b033c1c6c615071b0f741c6c125071b04c41c6cb8b071b03bc1c6c38d0d770a7435dc2990d7714bc35dc4a50d77053435dcb8d0d77231c35dc79f0d77215c35dc6e10d771c0435dcb890d77151435dc3bd0d7707d435dc4cf0d77159435dc7350d7713cc35dc4e30d751dd679187759e0a16367a0858c88ef2e2423bc4cf08ef134423bc75708ef066423bc89d04210e3e1bf838f89a60e3e362838f8dbe0e3e2a2838f8c060e3e267838e887f20ec28e40af899e02be23b80af85ce02be0c6843e81532e7c054c38901530ff4054c56901530e44054c0af01530f74054c4a501530494054c14b015322cc054c0ed01532e2c054c84b01531b94054c85f01532e24054c6f301530564054c0a90eeb1dd410f4651973a19465c186518c32194653386518ca213fa459cb9f116703bc47d48a387ba151a44cc87911330e545c5448b90ae122a3e7cf0f0f9f197c1b645e18bc22e0a29cc3e50a710db642e836d9e1e0db6785836d9e520db679f836d8cca0db614a836d91460db61b687cf9ee61f3e3b687ce892f0d7424b475d89d60b0235dc17d0d77066435dc75d0d772e0c35dc79f0d751e2e16886e08e6b1cd416045e79132368a2c7cf050b1b3c7c1f8c85d07e1115e0da84579ada115e180845783c6115e42e84579b5e115e6e484579bc6115e2de84579c6a115e72784578c6a115e19e845788aa115e1b184579b56115e6e284579bbe115e23084579c62115e72584578bea115e1a3845784d6115e77784579716115e742845781f2115e3268457812a115e32d8457851e115e7768457865e115e785845788b6115e79184578656115e7a0845788ba115e14a845784ce115e15a84579e3e0fc679e83f0879b2e2c1e6c235079b2e2c1e6c0ef097d08a611483cd879a1632114c3f50b1d069e2c381a790662e2201ec03f007b115c01ec1a7007b2e2c01ec03d04531d046f841a7807e069e22b87ac807f06d401fc03f034f36bc0d3c5e7034f2e240d3c229034f069c6dd45e7836a179e01f85e79b5e179e11485e7890a36f2180c78b060322cc5c341e38bce078e5c981e383c60c061808b9488af379c22b490595961962481c5690e5506d66b681b4905f0cf4417c455105f0d2c417cd41105f03e404a42e580ba0b9628282e585ca00c23f6c85d0fdb2e1c3f6c78b0fdb39043f6cddf0fdb0ccc3f6ce350fdb393c3f6c6350fdb19543f6c26b0fdb3bbc3f6c36d0fdb3bb43f6c65b0fdb19343f6c45b0fdb17d43f6c3310fd90c06180882f905e2df2429cb8710a71e9c429c85310cd174606685d088db19ac353440b819a206a1a8cb9306a30b841a8c46d06a30bcc1a8c2f106a3102c1a8c351120701545d045d187ba04ba0a1c85d028709740a1c1430ba308842e8cefb0ba31ca42e8cf090ba33cfc2e8cf230ba319942e8cf3b0ba12406227867e8b6306ac2d8c1b90b6123fe0a688ff87ba0f1a00dc6810037006c22948fd866623f63d68dde8fe73c3c3f9cf270fe73ca43f9cf150fe71fcc78445b196fe16c62a785b0914f0dbc453c683114f3f5c45348fb81ee23ee2b488fb84221106274838881e303c4220489796fe225e4d4889690ef033c43b45ff81a217fa2d3c5a7115d23d65c388f58456165a1b9c85d06e70ad41b9cf7506e73c941b9c81f06e73cec1b9cf3706e7198c1b9c66106e521767b6885d86d23daa428cb8d10a321e4372467b90a219ee42e867b971619ee5c0867b8a5219ea479c8590305221644284cc9043213441048bf8ad215c243bc6150895202e119880a88032e04200c69f0803100424e47f198561fc638087f197161fc616181148b7316e45bf47cf9e0a1f3e33187cf9e4a3cea25ac86509691f2e29785468c47084c5c6461196ca1842036c06d0c472e3410945df973a177e4228555935613fa036c06d0aab2e0c1064553882a15c2256c06d095b2e0c10642578a4a151a12ac36104ab2e7c12ac56904ab10e412ac39f04ab) (q (ReplayFast.packedGroup 6 0xd5c266401196fa004622980118d0200460088015802a2e82167c2b5059f3c94167c371053f3d0414f401b80362df2052cb89014b1d4c10e404582f601161be804587ba011682180459d7601165c68045a026011630a80459a86011630d804596fa011631080458c1601160678045808a02963ed80a58fa6029641a80a590ae029642580a58dde029644880a59136029672080a5825a029625280a59be202965c580a59d0a02965cf80a58d12029601e80a581d2029607b80a5829602962c280a581f202963e580a58a8a029620780a58f5a02961d080a581e6029614980a5853a029614c80a581de029639e80a596de029668b80a5872e029610680a5877a029637880a5899e029681980a5807e02960fa80a5842202967e980a5970602966dd80a5834e029622a80a58cfe02962df80a5840a02960ba80a5849a029604a80a586c602963aa80a5843e02963c480a5843a029614780a5836a029672980a589de029634380a58e42029615080a59b92029632b80a59b8a02966f180a58c8e029647e80a59bbe02963c880a588c2029672780a5920e029631e80a58f9e029672580a586aa029632a80a58cba029613580a589c6029635d80a59e1e029632f80a5814a0b3e5c482cf9cb60b3e24282cf8bea0b3e19782cf8c9a0b3e22d82cf8bae0b3e32d82cf86560b3e7a382cf91f60b3e22e82cf86a20b3e78582cf84ce0b3e3f982cf856a0b3e79f82cf9e4a0b3e1b8829f852a0fc2052c03d014b00fc052c5bf014b1d54052ce53014b195c052c647014b3c3c052c65f014b087c052cdbb014b2e0c052cfd3014b179c052c32f014b116c052c32b014b117c052c64d014b196c052c8fb014b0db4052cf47014b0d74052c82d014b1334052c439014b1ad4052c29f014b0544052c3f7014b1dfc052c8150da101160bd804587ba01165c680458c3601165be80458c2a011631080458c1601160678045859e011604480458b0a01161e38045825a01162a28045841a01161de8045829601160a280458262011626780459706011642e80459716011607880458f4e01163d9804597120116451804585a20116617804590f201165cf804580ee01160528045894e01162e48045808a07d2451c20f0dc921765c6885d8a5221765cf885d843220ee61786e4859f05ec167c3dd059f2e34167c61b059f2df4167c615059f033c167c83b059f1b54167c78f059f1b94167c2d1059f30bc167c85d059f2e7c167cb8b059f095c167c851059f217c167cb89059f1514167c4cf059f0b3c451c7b311470224451c3c7114704b4451c14b11470514451c07711470834451c205114707c4451c1ed1147129c451c43d1147003c451c2d3114705b4451c5330d6901164238045808a228e39388a381ae2e8242ec3dd10bb2e3442ecc2f10bb10345cf483b9706083216ec2dd1711026604b809981320a9a40fc66111651fb648085c28f9f18d43e7c6370f9f39743e7ce4b0f9f12143e7c9070f9f0cbc3e7c45908c1179613586ba8b1f2e4c2c7cf150b1f17942c747bd93521ef649c8a228ceb118433ac65b0ceb241c33a427b9a5209ee13d8d268b1f3c8c2c7476d87fa1ef2396c6550e5b1934396c26b0e5b196c396c6bb0e5b23ec3e7458d898615c2180c3010b1b0ad42c6c76d0b1b3c942c6471588c2241a379cb8b0de7217c38a46419a0219063208d028d23047c348c131117101de03b84cc8ca313ac27045b78cb623ea26cc17d03e91076261841d8ab210e21ebcbe70aed03b623f80ed8b6e136203bc41d0add008e2548023894e008e5be80238112008e10b80238b92008e096802380ee008e07680238de6008e011803a874f01641d3c05b074f2e4c1d3c54f0ab904b6328812c8743186c1d0cb7d074302241d0c6150743033c1d0c3a1074f0e9c1ebc3d70d231594328cbd50249175e22c85d788c2175e48385d79c96175e2fa85d7868e175e13585d78d76175e1b685d791f6175e32d85d78c9a175e19d85d79d06175e22e85d78f5a160622d832a806700cc5be4381876a1cb20bdc17b11fd0b7610e82dd8b020b720bdc38102f705ec2ebcb8d0baf0b442ebc3dd0baf175c328cc230dc9175e5c685d785a2175e47783c68703186c1c0c0cf070318541c0c17b070323fc1c0cb7d07032e341c0c8350703212c1c0cb8b07030f741c0c12507030a4c2c242dd95da175a122cb9d048b299c2ef417b848a05ee5ce817b82f60b761c082dd96e60b720bdc17b0ca30f74328c8ff0ca30f1c328c749171905ee122817b914605ee3ec817b8fa605ee1ee817b8c2a05ee30d817b96fa05ee067817b91fe05ee044817b878e05ee5c6817b824a05ee41d817b8ca205ee425817b82f61a465c58691853a07d20f1c1e30fd90dce0f1837286e3078c40f43639ada0d8a180c1e3060321741b84279860209e66b6827886bf35b41af423b9ada08ea1bac85d06e9044e6b68112851f35b4147400b83c6002a2f6c1e30bd919de42e8676856b078c15a468b90ba1a42323c1e30c8d0cae180832a807b00f4345c3010d1517ae18085eb807a17aa483c3011c6123ee0f18eec916721747b8403f807e379a0dac1b51b61227601f8de88f230c0471a4755860238e235dc1e31ddd138e0f18ef2887f21747b9438f90ba3dd21c6c1b51b5d09163c88245819e091630a824587ba09162528245829a) (ReplayFast.packedGroup 6 0x13ac03acb7d00eb06ec03ac1c300eb06fc03ac2c100eb09fc03ac03b00eb00c403ac07501430284111c2eb044715a4111c22308f10dce5c4837389d60dce3288373911e0dce28f837388360dce111837391720dce2938476860b2e24182c4eb060b2e0c182cb95060b125c182c35d060b11fc182c4bd060b0cd4182c41f060b223c182c51f060b0bb4182c171060b11dc182c199060b1d5c182c005060b0724182c893074d09d668082759126340a0e8cdd703a307446ea41e3972a078e176833483170fa4416417b9faa05ee45986828273026c01940ed96de20f200dc01b11fd008e10783828037008c00dc61b00372df400dc3dd0037006c076cb9f01db05ec076c0ed0273022409cc20d0273151409cc53b02732e0c09cc37f027304e40c5cb8b031709540c5c7cb0317087c0c5c74b031711ac0c5c87d172503b60bd80ed971a03b642b80ed81da062e5c1818b8f1e0e0a076cb8d01db008c076c0ed03172e740c5c17b03170f740c5c4810317120c0c5cb93031726c40c5c41909fd05ee00d817b973e05ee011817b890205ee5c6817b96d205ee617817b973a05ee23f817b88fa05ee5c9817b841e05ee372817b8fa60e6a00dc01b02f705ec0c5c585031714a4473417b803605ee5c6817b90e605ee5a2817b841e1b9200dcb8d003721cc00dc3dd003705ec00dc01b0317062c0f1cb8303c71e3c1c1418b971a062e011818b81da062e5ce818b8902062e241818b9726062e4d8818b883213fa0bdc3dd02f7095c0bdcb8d02f721cc0bdc02302f7186c0bdcb7d02f718540bdc0cf02f702240bdc58502f704b40bdc52902f708340bdc54502f72e0c0bdc13902f7083c0bdc17b0317062c0f1c46b03c7087c0f1c1750e4905ee2a2817b804605ee310817b8c1605ee078817b8f920e8a00dc37d0037170c00dc17b00370f7400dc25700370ffc00dcb8d0037008c00dc4810037410c00dcebb0037185400dcd430037186c00dcb7d0037033c00dc0ed00372e7400dd03100372dd400dc67f00373f4c00dc44f00370c1400dc8950037103400dcb8b00373a0c00dc7410037217c00dc8630037218400dc03f00372e2400dce5d00370dcc00dcb83003736ec00dc5e10037192c00dc5af0037167c00dc5b50037340c00dcd1700371e1c00dcb9300373c5c00dc33d003711cc00dc46b0037115400dc5e70037087c00dc36300370e3400dc01b03c736ac0f1cdc903c709d40f1cdc503c7378c0f1c28f03c7377c0f1c33703c70cbc0f1c33303c71d540f1c79103c717ac0f1ce5503c719140f1c63b03c7191c0f1c35503c719740f1c4e303c71a340f1c54503c712b40f1c1e306f73d1c1bdc08906f705d440d437397ba008a182cb8d060b21cc182c20f0dc909560ba8255839a07d2103c65b01d323ec074cf0b059d008e5c680238c36008e5be80238c2a008e067802387ba008e01180e9840e03a62a380e98a8a03a61bf80e9841e03a61c180e98dc203a641a80e990ae03a642580e98df603a609680e9894a03a65c580e981e603a607482558296095614e825583ea0956102825582ea09560c68255843e095612a830590fa0c165c9830586c20c162be87fe84ab3aec12acb8d04ab05ec12ac3dd04ab151c12ac02304ab033c12ac61504ab186c12acb7d04ab081c12ac20f04ab0e0c12ac84b04ab3a1412ac6e104ab1c0412ace5d04ab151412ac4ad04ab390412ac85704ab37c412acb8b04ab1eb412ac03f04ab16fc12ac75504ab394c12ac63b04ab0d5412ac65d04ab138c12ac83504ab083412acdbb04ab350c12ac0f904ab1bc412ac45504ab0d8c12ac1b504ab372412acde304ab1bec12acb8904ab04b412ac29d04ab07d412ac18d04ab179c12acdab04ab371412ac8fd04ab1e4412ace4f04ab18d412ac65504ab09ac12ac6bb04ab3c3c12acddf04ab118412ac90704ab392c12ac5f504ab193412ac65b04ab23ec12acf0b04ab3ca412ac03d04ab191412ac64704ab197c12ac17504ab1e2412ac21f04ab081412ac4a504ab345c12ac62104ab182c12ac6ef04ab2e7c12ac73d04ab052c12ac29904ab03a412ac0f304ab0df412ac68904ab1ba412ac2d104ab1f4c12ad04304ab404c12ac3bd04ab0e8412ac56504ab069c12ac24d04ab025412ac21d04ab0a3c12ac72104ab0cbc12acf3f04ab116c12ac29504ab0cac12ac45d04ab099c12ac2b504ab3c9412acf3b04ab0dec12ac255060b40cc182c67f060b1a1c182c2cf060b0dcc182cfd3060b3d1c182c3b7060b0c141e3c7bd06a109565c4825589e20956065825590d2095616284cc840f2e0c106404587ba1032011c17b00470f74011cb8d0047186c011c6150047033c011c04500472e74011cb6900472dd4011cb9f004721cc011c3c70047151c011c40f0047083c011c6e500470b44011c7010047062c011c36100471334011c88500471074011c55100471cac011c3a500470514011c2550045062e5c5818b971a062e1ee818b8a8e062e1cb818b973a062e20c818b973e062e439818b8c36062e5be818b8c2a062e310818b8c16062e067818b9726062e2da818b94da062e4d8818b8d5e062e35c818b840e062e0f3818b843a062e106818b8ace062e3e4818b8dbe062e301818b8316172604485c98db6172633e812c88a70844229c56908a70e7c21c43c79706083200ac4a7002b))) (q (q (ReplayFast.packedGroup 6 0x5ec201408b851e022a050c08904a901d603a82668117099c03cc32f00eb160422e404786c6011e22a80478696011e6a180478ce60252012c663087d006e147832e801f033c007c615001f006c007cb95001f186c007cb7d001f022c007c00f004b2e3403a400f801e00963ec8025804a011e5ce80478c36011e5be80478036011e5ca80479096011e5c5804787ca011e20780478f52011e10680479726011e43e8b82801f033c007c615001f006c007cb95001f186c007cb7d001f022c007c075001f006c007cb95001f033c007c61b001f1854007c025001f003c023cb9f008f2e74023cb8d008f2da4023c3e5008f2df4023c08b008f1d24252400f801e011e107838280572e54015c08b00570f6c257400f971a003e012800f973a003e30d800f96fa003e00d800f972a003e045800f8c2a003e310800f8c16003e067800f96e6003e5b4800f87ca003e1ae800f867e003e257800f897a003e19a800f808a003e176800f85de003e20c800f9092003e29c800f9046003e475800f9072003e03e800f8296003e023800f80da003e186800f89ca003e085800f8f36003e5ce800f9726003e4d8800f9716003e5c6800f801e00ae5c1802b94da00ae2da802b8d7200ae35e802b875200ae0f3802b843a00ae33e802b8b8200ae03c8108801f2df4007c41f001f0944007c4a9001f10f4007c171001f2e84007c00f005500960508025804a048e30d812396fa048e00d8123972a048e04581238c2a048e067812387ca048e16a84a481e307e418540a1971a028601280a18c3602865be80a1803602865ca80a18c2a028606780a187ca028629c80a18a8e028614980a197160286425879a804b186c012cb7d004b006c012cb95004b022c012c615004b033c012c075004b006c012cb95004b0f94012c0250143186c050cb7d0143022c050c6150143033c050cb8d01430284078c84901e314e4078c0f102471f4c091c84b0247215c091cb8b02471e94091c54702470a74091c8e502471d0c091cb93095d03c65c680f196e61d22050c01b01432e54050c3e501430094050c61b01432df4050c0a101e32e4c078c0f102471f4c091c20d024708642b340f1803603c65ca80f1819e03c630a80f18c3603c65be80f1804a03c60788123971a048e3a4884881e32e54078cb8d01e30f94078cb7d01e32da4078cb7501e32e7c078c6ef01e30114078c20f01e32e2c078c84901e3208c078c54701e32144078c51101e3144c078c41d00ed02a646d8b8a80eb053444040539706014e35980538d6a014e0d087d080a32e7c028c5290881009606780258c36009630a802580360096012805196fa01465ca8051811601461f28051894a0532015c0530075009630d802596fa009600d8025972a009604580258c2a00960678025971a00961f2802580ea009605480258fa60096425802590ae009642480258a7200965c5802580fa009607980258a8e009629480258a5e00963808025853a00965cf802583ea0096107802580d200960ba8025831a00963708025843e00965b7802596da00961d0802586ba00961028025874600961de80258872009619a8025899a00962b2802587e6009607e802581d60096012802b805601460a88050815301d4054c01b01532e54054c3e50153083c054cb8d01531b94054c7010a8d02864148b9480eb2e2403ac01b00eb2e5403ac3e500eb2e3403ac61b00eb2df403ac08b00eb185403ac62100eb182c03ac0cf00eb083c03ac0a100eb01d4054c0a901e31f4c078c84b01e314e4078cb8b01e31bb4078c7cb01e30e84078c0ef01e303dc078c4cf01e31344078c21101e312bc078c54701e313cc078cb9301e30a64078c5b501e31f5c078c53301e31dfc078c27d01e30d74078c43901e3224c078c9a90ab902a610780a9815203c60dd8b9e815301d4054c0cf0153186c054c60b01531884054c6150153006c054c0a10153083c054cb9501530f94054cb7d0153022c054c539015312bc054cb93015302a4078c74301e30114078c6ed01e3151c078c7c901e102a65be80a9972a02a604580a987ca02a625780a9972602a62da80a9841e02a60dd80a98a7202a65c480a989d602a65c680a98dca02a634880a986ba02a610280a9897a02a619c80a983c602a602380a9824602a605481bf837e070e24081c38982070e1d181c38e96070e35b81c38ade070e30181c38a66070e04e877e837f14a40dfcb8b037f155c0dfc145037f052c0dfcb7d037f14e40dfcb89037f13ac0dfc3e5037f00540dfc077037f1bb40dfc0f1037f2e840dfc43d037f1ecc0dfc0d7037f06b413e4075819e01d630d80758c1601d631080758c2a01d600d8075814201d65c48075971a01d65be8075972a01d60458075838e01d60e08075838a01d6018807585d601d603a81bf909606fe29c81bf971606fe2b281bf87421c0a03ac20f00eb2e5403ac075037f06ec5cf4075841e01d65be8075811601d60dd807481432e54050c3e501432e34050cb7d0143022c050cb83014302840dfc84b037f215c0dfc539037f2e2c0dfcbd9037f1cbc2a340a1841e028605081bf973e06ee5c681bb90760e1a050cb8301432e54050c3e501432e34050cb7d0143022c050c305014301d4050cb6d01431d242ab4075841e01d65be807580ea028642480a186e61b9203acb8900eb) (ReplayFast.packedGroup 6 0x1fdc00fc7c1003f404c00fcb93003f40c400fc201003f37c400fc363003f393c00fc635003f195400fc5e5003f3c3c00fcf27003f0a4c00fc42f003f051400fc42d003f052c00fc4cd003f081400fc2f5003f3c2400fcf23003f3d0400fc335003f03dc00fcf47003f0b5400fc0a7003f1ba400fc6fb003f410c00fc1a7003f19fc00fc095003f1a1c00fc34b003f36ac00fcdc5003f377c00fc715003f392c00fc5f5003f193400fc5b7003f3c1400fcf1f003f3cf400fc025003f0dbc00fc43f003f3f6400fc683003f207c00fcf37003f3cbc00fc729003f02ac00fc221003f2e8400fc243003f007c10f40a79716029e3db80a7854e029e24c80a681ef2e2c07bcb8901ef183c07bc5fb01ef194c07bc55d01ef1a6407bc76901ef03dc1bac78105050cd65c98335970e0cd65ca8335866a0dd6049837586720dd60af837581560dd61e3837488772d4421dc6e102990f9610783e585de0f960a683e5838a1282177c43b0c4506ee15081bb9bc606ee19b81bb9ca606ee31d81bb86aa06ee15281bb866606ee72781bb8c6a06ee32a81bb8bca06ee78781bb9e4e06ee79f81bb85aa06ee01e81bb8cae06ee32381bb8d1a06ee34781bb86da06ee1f281bb8b6e06ee7eb81bb8c9a06ee1b781bb8bea06ee01281bb9c9606ee79d81bb85de06ee79181bb88b606ee0dd8f088877083c21dcb8708772dfc21dc9ab0877126c21dc2c908772e2421dc20d08772e0c21dc3dd0877183c21dc4d308770dfc21dc46508772e4c21dc5630877128c21dcb8b0877084c21dc3790877145c21dc6e10877151c21dc6e908771bec21dc43b094b125c252c1f3094910ee5c3843b971210ee5c5843b845610ee313843b89ba10ee533843b8e1610ee26f843b86c210ee266843b878e10ee10b843b887612a63f184a98d3212a65be84a98f0612a604484a984fa12a642381f488770d8421dcb8908772e1c21dc22b087704a421dc5930877221c21dc43b095309f4254c0850775128e10981c28937083c24d44a1973e12865c584a187ba103224dcb8709372dfc24dc4d309370dfc24dc5630937137424dc21309371b8424dc1c309370b441d8449790b60c62245c389091705242b844778f2e2082232ca6d07ad0b261bf82c989a60b22223c3d1088d11863c7838286e30ad41b844558f3e0e0a201c7ed173d03ee37880fb867a03ee69480fb9a4e03ee07d883283b736ec0edcb8303b7377c0edc45903b7076c201c5e700350f5e2aa8b9c86f30ab43c5430d97060c36359830d861a1f321bbcb9f06ef10f41bbc3d708450cfe010833e815b0de4056c403015b3f5c056c343015b207c056c0ad06ed08965be8225844a0bc2228c60f16fd0cfe24c833f97420cfe251833e88830e540fa4375970e0dd65c4837584560dd612d837583ea0dd609d80a685f30dd417c443f8cee1142201c6770cf10f96345867886ef0ddc4594337913a0cda01fc03f07c90e3644e83e4836b06d46e5432f836a3722150c38d1b910a3e14782a08227044c197426984d223ea1bcc379087d09b613684e2866f0cdc3aa43e58b7e1d52199c3330f210d8e2de879086970d2c1b140a782c2029a172c2e516f9039e0738b9e803f052400f40f581ea2e7a1edcb6d0969000e0638002878f092c3b5416f82de2e1a1dbc595170d0e9e0de85b0874322945c6438f89222e1a02cc0590c9d0e2e0be8464870f0f9c4ef410b82162e22079c0f3171504b60968b8086f723245cf437384362e320c7c18f0715076e6eb81db83b63752135cb9304d73c5c135c2fb0ee9094672582519b8a09420fcc03f03f316fc0fcc75503f3394c0fcc63b03f30d540fcc65d03f3138c0fccf0d03f33c9c0fcc38d03f337240fccde303f316f40fcc79103f3393c0fcc63503f319540fcc26b03f31aec0fccf0903f33c8c0fccf4103f300f40fcc65703f3191c0fcc68d03f30a4c0fccfd303f309d40fcc34d03f320bc0fcc3f103f30d8c0fccf1f03f336ac0fcc1f91e090d367e0834d80823f0a19fc49b043d0cd65ca833587b60cd65ca833581260cd61ac833486632d2c370430d94ba0aba10ec21d034d0c1679383058fe63c5a177c331120d00060008ba083cf1cec0f3c22103cf079c34342d58cca0e3a152c65d09c50a7e785829f9e0a0a7e786829f9e520a7e79182999e3e0a7a10ec247043b340410ecd03043b190410ec63104390a5600d845a82cb345c0b241f99b8a07e20b7c16f052b08cc13142938cda0a4e14a82938f1a3cfa140c9b1056d09fe048833484a3377c38a40c3856a030e1b880c39e4a030e79e80c39e6e030e06182518cc2094621f82519166229a0dbc48b171902d65c580b5845602d60db80b586fe02d626f80b591f202d605a8222836f2e2c0dbc55f036f18940dbc1b704a31cd4111423d8d9e2e72111c2d104470844111c6e90549086634685d683f323ec0fccddf0ce9079e394836c8387070c28b408b812a022a079c0f303cf074c154410d821a0aa2074c32b01d31934074c45d01d3196c074c26701d1078e0c6834c83ab202c5c341c985e6128203cc28f00f1047e08b811f823e04a20e2cb8d038b0e1c0e1cc2b0dc106ee19781bb85f606ee0dd828e837f11541b141bb84f602520bdc52f03a905c65c1817197b20722091c23d0581042e13f810b97c60a02084cf3702133f5c084c6610213)) (q (ReplayFast.packedGroup 6 0x560408015970e00562c280158e46005600e8015829a00565c6801588a2005626f801589ba00560a58015828a005600a819b973e066e5b4819b8dc2066e2b68262802b2e2400ac4cd002b161400acb87002b114400acb7f002b23ac00ac015033710f40cdc16d033708b40cdc55d03371e040cdc7270337211c0cdc1ad03371e140fa417f970e05fe269817f89be05fe26e817f86fe05fe00e817f829a05fe5c6817f96fe05fe040817f8c4e05fe1e1817f8d7205fe5b9817f8b0a05fe224817f973e05fe292817f841a05fe5c1817f88a205fe0b6817f841e04ba0b6c5b502db16940b6cb9302db2df40b6c08902db07d40b6c2d302db027c087c43d021d04be5c1812f8aba04be0bf812f833604be35b812f83ee04be0b3812f841204be408812f971204be190812f8f0204be299812f95ee04be57c812f882204be25d812f8e1204be0b58642803b0f7400ec545003b0074097c213171900765c3801d87ba007600e812f82f204be0c3812f970604be5be812f91c204be457859c803b084c00e407f96e601fe5338626803b083c00ecb87003b083400ecb83003b007403fc45100ff007c03fc08100ff0f7403fc43100ff2dfc03fcb8300ff0ac403fc43500ff2e1c03fc07f025f1204097ca67025f1614097c885025f0474097cb9f025f0a04097c653025f2da4097c383025f1b84097c699025f2194097c593171501fe00f807f810201fe1ee807f96fe01fe5c1807f970e01fe269807f86fe01fe158807f8c4e01fe35c807f889201fe140807f8aba01fe35b807f902204ba00ec20d003b2e0c00ecdbb003b3aec00ec20f003b2e1c00ec4d3003b40c400ec4df003b137400ec37f003b007c00ec3dd003b020400ec2b1003b10d400ed043003b37c400ecfd3003b390c00ec03d003b2e4c00ecf15003b15ec00ec8bb003b0f0c00ec6b9003b2dcc00ec585003b112400ec40f003b2e7c00ec37d003b0e5c00ec525003b17fc00ec211003b3a0c00ec3ff003b221400ec3f9003b0ff400ec07f003b1adc00ec6b3003b066c00ec12f003b121400ec815003b1c0400ec7fd003b0a8400ece5b003b0d5c00ec2e5003b0e3400ec645003b2e5400ecf47003b022400ec1eb003b394c00ec647003b2df400ecdd5003b18ec00ec6e3003b1efc00ecde3003b0d5400ec729003b0d8c00ec2a5003b393c00ec68d003b18d400ec68f003b195400ec5e5003b1fcc00ec143003b00740b6c239043d04be2d08b8880ff16ac03fcb7d00ff022403fc505025d0076102801d842e00765c1801d841e007600f801d9fa6007635b801d8d6600760cd801d8dfe00763fe801d86ae00765ca801d9e8e0076172801d80fe0076044801d83d600765d0801d96fa0076371801d8286007610f801d803a05b2172cb8b05cb007c172c3dd05cb0b9405e435797160d5e00f835787ba0d5e37b835781260b96427842885031694140cb7d05030224140c2e5025d0206040828184262e32040c3c701030da4040c3dd01032e1c040cb6901032dcc040c40f01032e2c040c36701030d5c040c35d01030d84040c545010320fc040cb9501032e4c040c37f0103137c040cb7f01030a04040c20d01032e0c040c2c501032024040c5b501031ae4040cb7d01031ab4040c3a90103061c040c089010322d4040c1f50103131c040c4c301030814040c30301030f34040c08100ed0f365be83cd81120f365c383cd830e0f365cf83cd87ba0f362bf83cd825e0f3642783cd8a1e0f363cd83cd8ad215ba10cc2a504310f1e1ee83c78a8a0f1e5c383c78c4e0f1e16283c7841a2e0a08fc263023f04a408fc11f0b750df6201837c86eb170c1be43378d120df219ac56906ed09ce0a68273970e09ce0e282738dc209ce5c582738ada09ce11a827285df05f4177c17905df061c177c73316f9090e10d8b8c844b378c19b42219b5606d200fc4b1003d02ae5c380ab973e02ae22380ab89be02ae26e80ab971602ae29480ab881a02ae1e680ab8156070e10881c3846603d2056c5f10159007e00f81c3970e070e26981c3973a211200fcb87003f007c0e1cb9d0387134c0e1c54507b9007e00f81c38a8a0f72087c21f021f11ac26640f783862e3200fc20f003d02ae08780ab8a8612fa00fc213003f083400fcb83003f2dfc00fc9ab003f2e1c00fc627003f298400fc4dd003f134c00fc37f003f0f9400fc629003f1c2c00fc563003f0bbc00fc60f003f119400fcb93003f137c00fcb8d003f145c00fc6e1003f071400fc3dd003f0b4400fc56d003f2e2c00fc0f3003f007c055c49701571d94055c54701571ba4055c42f01570514055c42d0157052c055c20501571da4055c5650157029c055c5a50449029e5c480a79706029e2ae80a78d6a029e3c080a7855e09f200fcb7f003f2e1c00fc4d3003f083400fcb83003f0dfc00fc465003f3c5c00fce43003f36ec00fc9ab003f189c00fca61003f137400fc3e5003f18a400fcb89003f1fa400fc2a1003f1f9c00fcde3003f0cdc00fce53003f00f400fce5d003f18ec00fc36b003f3aec00fc647003f0bbc00fc1c5003f3a1400fc355003f0a9400fc68d003f137c00fcb8d003f1b8400fcd17003f03ec00fcb8b003f03e400fc2d1003f15b400fc0f3003f0fac00fc3dd003f145c00fc37d003f1c2c00fc563003f299c00fc60f003f10ec00fc689003f) (ReplayFast.packedGroup 6 0x2dfc043cb87010f2e0c043c451010f007c043c6b9010f2104043c4b9010f04bc043cb7d010f16d4043c089010f2e4c043c2d3010f0d84043c453010f005c0874035810200d65c1803581b600d60018035806a021e42d8087970e021e00f808787ba021e42680879716021e04080879706021e269808786fe021e09480878b12021e5c98087881e22ea01acb87006b020401acb83006b114401acb7f006b2e1c01ac01f006b0f7401ac087006b020401acb83006b01fc01acb69006b2e7c01ac257006b137401ac003006b1e3c01ac8eb006b04c401ac841006b2df401ac16f006b2e4c01ac72b006b0d8401ac229006b221401ac431006b11ac01ac30f006b0c2401ac21f006b005c01ac177006905be5c1816f8f1e05be5c3816f89a605be1bf816f8d7205be26f816f89ba05be2da812e82631204098c2c50263221421a4087970e021e04080879706021e03f808789a6021e26e808786fe021e00180878f1e021e1ee808781b6021e31380878e16021e1f58087858a021e1d480878262021e16480879712021e2a380878e46021e26680878f36021e4568087810e05be1dd87468263007c098cb8702630f74098c08102632e0c098c07f0263189c098c70b02630b14098c435026322145cf411f9716047e5c4811f8582047e0cc811f8a5e151a040cb87010305e4040c081023f0f742a240db88a22e1a05ac529016b1c0405acb8b016b21343724081848602065c3808189a6020606d8081973e02065b480818592020604080b5800602d610d80b5841e02d65c480b5970e02d606380b5819e02d608f80b5971602d637080b586f202d208fc84d0855036e5c380db803e036e04080db96fe036e06380db89be036e1ee80db856e036e5c980db86c2036e47584528103000c040cb870103020406dc14d01b72e3406dc0db023f2e7c08fcb69023f0b2408fcb89023f0edc08fc263023f2e2c08fc56d023f213437340e78dd6200a06dcb8701b70f7406dc08101b7053406dcb8d01b7036c073cb6901cf137c073c4dd01cf000c073c0e7023f2e2408fc40f023f2e3408fcb8b023f213408fc85f023f083c37240e7876e039e3a680e681b70dfc06dcb8701b7134c06dc3eb01b70ea406dc08101b7053406dcb8d01b7137c06dc4dd01b7000c06dc26301b7036c08fcb89023f0b2408fc11f02632e2c098c235026308cc19a411f971a047e42688bc81b72e3406dc3b701b72e2c06dc84d0e9102061b98081970e020626f80818006020600f808187ba020606d808197260206395808186c2020615880818102047e5cf811f96d2047e08f813190b622da040c01f01030f74040c00301030204098c0db02632e4c098c72b02630d84098c4831109036e5c380db87ba036e00180db89a6036e1bf80db81b604c65cf813196d204c61648131878604c611e8131971204c652f8131876e04c61318131971604c611b81318ada04c642681318d9604c61cb854681b70f7406dc0db0263103c098cb870263000c098c0db02632da4098c4df02631374098cb8b02632134098c0e702632e24098c85f0263086c098c20f0dc9039e13180e7970e039e40780e7845e039e21e80e78ad2039e3cd80e681b72e1c06dc26301b7134c06dc4df01b7137406dc37f01b70fac06dc3a901b7036c098c23502630edc098c16f026315a4098cb8902630b241bb40db81b6000a040cb870103134c040c4df01030dfc040cb7301030204098cb9302631cac098c13102ff2e7c0bfc2c902ff2e240bfc3b702ff2e2c0bfc84d07b504c6481813187ea04c61f78131970e04c613181318b4204c611a8131971204c623b8b8a81b72e2c06dc84d116d02065b984aa803b10f41bd400387ba000e0018544802b204c00ac7f10eed000e00e8003829a000e5c6800396fe000e040800387ba000e5c3800389ba000e26f8003800600561298015849600560bc8015830e00560b9801585de00565c1801596fa00563f180158b4a00562c280158aba00561cb8015841e00560f78015897200560928015890200560988015899a00563918015896600560ae8015843e00565c4801582a2036a001cb870007134c001d0310007137c001c4dd0007007c001c01d00070534001cb8d00072dfc001cebb0007345c001c14b00070514001c0810007410c001cdf100070f74001cfd30007390c001c03d000705fc001c481000715ec001cb9300073c5c001c20d00072e0c001cdbb0007299c001c45100072984001c7e700071614001c03f00071334001c39700071c8c001ce530007083c001c20500070054001c48500070b24001c7010007161c001c4b300070a84001cb9f00070df4001c6e500070cf4001cde300070ffc001c8eb000714a4001c41d0007156c001c551000705b4001c36300072e2c001ce8300070e7c001c55d0007194c001ce4f0007011c001c84f0007195c001c27b00070844001c63d000736ac001cd430007191c001c09500070d54001cdc50007006c001c2a50007377c001c45b00071a34001c71500070cac001ce4b000718dc001c45f00071954001c64d00071794001c5b700073c3c001cf0b00073c9c001cf2300070a4c001c2cf00073d04001c3f10007099c001cf1f000709e4001cf0500070f04001c2f500071874001401582fe00561068015970600565338015840a005610780158902))))) (q (q (q (ReplayFast.packedGroup 6 0x73e15986e483971c0445641c5872e071629486f2837701140ddc331173d06b611f84be834b215c15e419b8ff2396a0c8c1d90323073c3a5418d855e1ada0bfc59916f905de5bf81779352210a011c213004505d600f817582fa05d636e8175878a11020b7c01f02df11c40b7c46902df0e540b7c60302df083c1d141398bea04e622f81399cba04e61958139890a0a52098cb8902631e0432140159fa600565cf801586fa00561ff8014825f00f4097ce85025f1914097cb8b025f03e4097c6f1025f0254097c34b025f0cbc097c38d025f394c097c63b025f0d54097c00b025f0a94097c68d025f0a3c097cdc5025f3794097c363025f393c097c635025f1954097c5e5025f1fcc22b4079807e01e672980798c7601e61aa8079865e01e66f1807986c601e672780798c6a01e632a807984da01e601e80798c8a01e600580798bca01e678780798cbe01e614780799b8a01e66ef80798e2a01e672580798bea01e632680798b6e01e6785807986da01e67948079859e01e6394807984ce01e6382807882530eb4094c3e90ca5047e0ba811f831a087a087c5b7059d03460688b7e821b3f04086c3fb1f85036e196888a81a317cc068cc0b0a15031e43c88ce816b083c05ac213070502ae2e78b8a814f2e74053c245014f299c053c431014f0eb427f4003970e000e00180a789a62e72043c85f0dc9020625b8b8280ff1c043704041973e01065ce8041887a010601a804189ce01064288041843e010629a8b8a806b138401ac41b0f41007e00f803587ba151200fc003003f2e7400fc4d3170d005e3d88336802b2e4c00ac7f3002b0a4c00acf15002b3c2c00ac36d002b3c8c00ac761002b3d042c74003803e000e1ee8003800600561d68015802e005661a80159726005600a8035877e2e3200ac015006b0f742a240158b0a005600f8015802e00560018015962a005661a8015972600561ee801586c200561cb801596fe00564d2801583be00565828015970e005626e801589be005600a8035890200d6530803594ce00d62668035910a00d65cf80358ee600d60208214802b2e0c00acb87002b05e400a4017841e005e0018017803e005e1ee8017970e005e01a8017829a005e5c68017802e01fe068807f818e01fe0ef807f8b0601fe5cf807f96d201fe370807f838a01fe139807f85a201fe435807f8166088a00bc3dd002f151400bc003002f007c00bc3dd002f077c00bc07f002f00d400bcb7f002f26c400bcb93002f0d8400bc14d002f2e3400bcb87002f137400bc4df002f020400bc087002f2da400bcb73002f2e7c00bc559002f149400bc569002f221400bc41f002f11ac00bc841002f087c00bcb7d002f05dc00bc017014f00cc04440878102021e00f8087806a021e001808787ba021e0ef808780fe021e5c3808789be021e269808789ba021e1bf8087829a021e5c680878dc2021e0e280878a2a021e139808785a2021e38080878df6021e1d48087810e029e5c180a78322032a043c3dd023d020600f8081806a0206001808187ba02060ef808180fe02065bf8081970e020626f808189ba02064d88081972602061b08081829a02065c6808189720206040808796d2021e5b98087973e021e29280878ad2021e442808788d6021e10f80878472098a040cb870103000c040c01f010300d4040cb7f010312e4040c4d30103137c040c4dd01030dfc040c3dd0103077c040c07f01030474040c9b101032e4c040c36101030534040cb8d0103052c040c14501030eb4040c6e101030714040c515010309cc040c2d101031c04040cb8b01030ea4040cb8901030204043c5dd010f0694043c441010f0e540864081971202060798081971602065c98081842202062b280818b1602062d18081839602061ca808188d602060d2808185e6020613e808188ce020619f831280ff0f742a34035800600d61ee803586922dfa001c003006b2e341094003800600d61ee85448007000c01ac3dd006b021c01ac84d006b2e2c01ac40f006b2e1c01ac4d3006b0dfc01ac081006b2e0c01ac8bb006b3c5c01ac01f006b00d403fc14d00ff3aec03fc00300ff021c03fc84d00ff3a1403fce4300ff36ec03fc85b00ff350c03fcb8b00ff03e403fc6f100ff06fc03fc62700ff298403fc20100ff13b403fc07f014f1e3c053c6e1014f0fac053c3a9014f02ac053c2c9014f3974053c4dd014f2e24053c7e9014f36ac053cdc5014f377c053c7f7014f404c053d031014f410c053cb51014f0cdc053c67f014f1a1c053cb4d014f3f0c053c86f014f21c4053c56d014f0b44053cb93014f345c053cb7f014f1144053c4df014f0f74053cfd3014f151c053c531014f069c053c765014f07c4053c1f3014f029c05ac81b016b167c05ac5af016b1eac05acf47016b1e1c0dd40ab85a202aa043cb87010f007c043c3dd010f00d4043c081010f2e0c043c003010f1e3c043c385010f01fc043cb69010f2e7c043c257010f0534043c6e5010f0b44043cb7f010f1144043c4d3010f137c043c4dd010f0dfc043c585010f1124043c0b5010f2e24043c08701b7120406dca6d01b7298406dc2c501b7133406dcb9301b7114c06dc1f101b707cc06dc55101b710f406dc22f01b7036c087c55d021f029c087c781021f1b5c087c1390e4d036e2d280db91420b4a043cb9f010f) (q (ReplayFast.packedGroup 6 0x390401ac03d006b069401acdf1006b084c01acebb006b0dfc01ac20d006b36ec01ac205006b085c01ad013006b083c01acf47006b2e5401acfd3006b345c01ad043006b0e0c01ac3a1006b1b8401ac07f006b212c01ac6ef006b350c01ac2d1006b1ba401ac6fb006b2e2401ace5d006b2e2c01ace85006b2e7c01ac337006b069c01ac0fb006b179c01ac645006b03e401ac7ad006b05bc01ac095006b06fc01acdab006b088401ac647006b00fc01ac01b006b371401acde3006b394c01ac459006b116c01ac363006b18ec01ac715006b0cac01ace4f006b0d5401ace4b006b117c01ac45d006b18d401ac2a5006b0d1c01ac64d006b09a401ac267006b179401acf0b006b3c3c01acf29006b197c01ac293006b00d4061c6c90187173c061c0f301870204061c0850187030c077d03301df19fc077c68701df0c04077c7bb01df0434077c0ef03630aa40d8c769036308040d8c395036306c438940c39636030e28683b2810b2e2c042cb89010b085c042d009010b1e24042c4c3010b168c042c0850871020604080c38736030e35980c396fa030e5c980c380ba030e05080c386c2030e18980c3843e030e0a784cc806b3c3c01acf0b006b3ca401ac2b5006b3c9401acf41006b0b5401acfd3006b007c01ac6df006b1b3401ac6dd006b180c01ac175006b1fdc01acb7d006b07ac01ac29d006b097401ac12d006b1f1c01ac0c5006b1ca401ac7bb006b030c01ac1e7006b09c42e6400b8b0a002e0058035973a00d600f8035806a072642581c99716072642b81c996fe072600781c98a5e072629581c980a6029a075cddf01d7006c6e340ad803e02b61d680ad873e02b61d280ad8afa02b617180ad842202b638c812c814f2e4c053cb9d014f299c053cb73014f2e2c053c20f014f0f74053c01f014f003c053c20d014f085c053c205014f1514053c213014f1324053c4cb014f1df4053c619014f1064053c06d014f1b84053c0a7015b2df4056c05d015b13fc056c6c9015b0b44056c145015b0284056c3ad015b173c056c0f3015b0bc4056c1c90621014e5c98053803e014e42580539716014e2948053973e014e2988053973a014e533805396e6014e42c8053841e014e1ee80538faa014e36e805389fe014e308805396fa014e1b08053875a014e5c480538c06014e26480538872014e178805386f2014e14e8053852e014e0758053819a1da2005c01f001700d4005c00b00a72db4029c6ef173d002e1ee800b8a8e002e00f800b806a002e425800b9716002e5bf800b801e002e104800b842a002e268800b8252002e07c800b90b2002e6a1800b90ae002e6f8800b9e8e002e5ca800b9a2e002e298800b834e002e04a800b9d0a002e5c5800b8f5a002e01f800b8bd6002e269800b9c82002e729800b8cae002e07c800b8de2002e0df800b851e002e0da800b9bc6002e1b1800b9c9e002e31e800b86aa002e00580538a52014e5cf80538e62014e19b8053803e014e007805386fe014e36480538b9e014e267805387ba014e3e58053841e014e7e98053a086014e1068053842e014e10280538426014e26580539b76014e3a180539d76014e370805380fe014e21880538872014e6e280539726014e78b8053854a014e16880538dea014e30080539712014e72e8053828a014e6ef80538d1a014e07980538bce014e31a80538e2a014e17a80538036014e32a80539c96014e786805388b6014e2f280538bea014e79380538656014e78480538c9a014e149805388ba014e79180538b6e014e13380539e82014e1b880538bda014e16a80539e7a014e2f88053815a014e0128053903e014e1a180539fae014e029821b9faa086e436821b84de086e33f821ba066086e533821b8a1a032a029c68300a70be4029cfc300a717bc029ca0100a71d84029c72900a7183402942158412085600f8215806a085642582159716085642c821590ae08565ca82158b0a075e00f81d78dba075e5be81d78112075e36681d782fa075e26781d789a2075e5bf81d7801e075e09481d7841e075e1ee81d7872e075e29481d78a62075e5cf81d78eb2075e30181d78926075e05181d7872a075e0eb8215853a085614b82158522085612e8215825a085609382158f8e085639f8215819a085616d8215828a085603482158d7e085627782158dc2085603f821591da085647b82158dea085630082159712085630682158a1608563c0821584fa08560d8821582b608565d0821587e60e72104c3dd0a8900d601a81c5973a07165b981c58426231a020c4d30083007c020c00f00830dfc020c6c30083133c020c4d100831b74020cb7d00831b7c020c6030083058c020c0fd00832dcc020cb6d00832e7c020c1c500832e24020c4eb008103f604480fd87ba03f600f80fd870a03f60e580fd915a03f621b80fd91b203f65c480fd840203f628080fd81fa082603985d0840313c444c404189c2010614280418a6e234a01ac20f006b0f7401ac01f006b2dfc01ac00f006b161401ac545006b084c01ac4c5006b132401ac4cb006b20fc01ac37f006b133c01ac79b006b04a401ac8c7006b1b9401ac6c3006b10c401acb73006b2db401ac041006b00d4100cb9f0403214412441a586fe069603681a483ef1e7c1d141ef971207be1bc80ca83b3007c0eccb7f03b3003c09441cf85a2) (ReplayFast.packedGroup 6 0xf74005c01f00172dfc005c00f0017410c005c00b006b085c01ac205006b161401ac545006b084c01ac37f006b01b401ac03501e72e74079d03101e714ac079cb9301e70d84079c10d01e71964079c6c901e7212c079c85901e71bbc079cb8b01e7350c079cb9f01e70cdc079c0f901e714c4079c40f01e7173c079c67f01e71bc4079c6e101e706fc079c2d101e703cc0a1c113028710c40a1c145028702140a1c473028704ec0a1c4cd02870c44014c029063502161028085803e02165c580858b9e02165bf8085841e02162c28085842602161ee8085973a021620780858dc20216168808581e6021610b8085801e02162958085972602161b08085886202160a2808585ea021678b80859d76021674280858a8a021603680859c82021601e8085834a02166f880858f5a021601f80859ca6021632b80858c8e021603f80859cba021631d808586aa021615280858d1a021610680859b76021619780859bc602161b180859c9e021631a80858caa02162f280859e1e02167938085852602165c480858a6202163e5808586fe021680980859fa602162f380859b5602166e280859bbe021638a80859c9602162fa80858c9a02162db80859e16021679180859e82021678280859e3e02160428143848e050e0a1816b8d0e05ae1f8816b9f8605ae39e816b969a05ae0c2816b8a2a05ae24080ee82872e740a1d00b02871fdc0a1c1bb0571021672e8085971202165c580858f5a02167428085973a021672080858426021675d808586fe021610680859b76021600f808596fe021600780859a2e021604281438d0e050e0fc8143934a23e2089cb8b022715f4089c7670159043600f810d96fe0436007810d8b0a043601a810d973a0436295810d972604361b0810d87ba0436109810d841e043636e810d8c0604365be810d83d6043608681138a62044e2078113853a044e14b81138522044e1d0811380fe044e0968113815a044e0668113816610e2086c00b021b1614086c01f021b180c086c163021b07ac086c6dd021b1b34086c6df021b05f4086cb7f021b003c086c035021b2e74086c52b021b2e4c086c361021b3c5c086d031021b0f74086c545021b01b4086ce41021b084c086cebb021b0694086c37f021b0834086cdbb021b083c086d043021b2e2c086ce83021b212c086c087021b2334086c023021b1b94086c6c3021b2e24086ce5d021b2e7c086c37d021b1124086c825021b375c086c10d022711cc089c4db022704ec089c8850227114c089c3450227077c18b410d807a0436322810d8c8e04366f8810d807e0436729810d8c7604361aa810d854a0436346810d87fe04365be810d86c204367a3810d972a04361ee810d9fa604362f3810d854204366f1810d86c60436727810d8c6a043632a810d8bca0436787810d9e4e0436149810d821a044e21c811387ea044e4428113819a044e0a181138bee00ca086c361021b007c086cb7f021b003c086c3ad021b0e7c086c653021b03340b64035803e00d65bf8035801e00d61ee8035801600d62a28035834a00d6036803586fe00d62c28035841a00d61078035877a00d62678035825200d601a810d892204361d1810d8d920436425810d971604363e5810d8a6204362e7810d81020436077810d818604360c2810d8406043638b810d82ce04363fd810d8342043632980fb971203ee18f80fb83ca03ee29980fb8f8603ee3e280fb882203ee25d80fb8e1203ee0b5813081871f5c061c0c30d6903be00f80ef96fe03be00780ef81a203be28580c39726030e2d280c386c2030e5be80c3899a030e17880c38142146a01ac03501870f74061c00b01871514061c4cf01870ef4061c01f018701b4061ce41018700f4061cb7f0187003c061c1a5018737c4061c21301873aec061c58501870834061cdbb0187404c061cf4701872e54061cfd30187345c061d04301871b7c061c6dd0187180c061c7e701872df4061c163018700fc061ce530187011c061c84b01872164061c6ef01872e2c061ce850187350c061cb9f01870cdc061c0f9018714c4061c40f018705d4061c29d01870a5c061c2910187195c061c7f701871bc4061c1a7018740cc061c25d01871da4061c647018706fc061c095018719fc061c7c701870314061c32f01870a3c061c68701871ca4061c7bb0187378c061cdc501870d8c061cddf0187393c061c715018718f4061ce4b01870d54061c637018704e4061c2a50e59011e00f804780da011e720804796fe011e0078047834a011e6f88047807e011e7298047899e011e01e80479d76011e1bf8047841e011e7e980479a2e011e82180478dca011e3cd80478d86011e61780478e02011e3748047973e011e5c480479cba011e0d3804787fe011e022804789d6011e07d80478bce011e31d80479716011e74180478782011e150804786d6011e1aa80478f66011e4138047808e030e6f180c38c8e030e15280c39a52030e6d580c386c6030e08980c39b8a030e72780c388b2030e22d80c38c6a030e38a80c38656030e32a80c39c96030e22f80c388ba030e2f280c38c9a030e13480c384ce030e78780c39e16030e32f80c39e52030e16780c386fa030e81980c396320eca01ac01f006b2dfc01ac00f006b002c01ac585006b04a401ac3dd006b151401ac4cf006b0ef401ac06d006b))) (q (q (ReplayFast.packedGroup 6 0x11641d83828017002c022cb83041901065c1804183320106435804185a20106020804589a201160b880458f02011602d850a80831d5c020c53d11a900d61688794805701b4361402986b2166a005c3dd0017007c005cb7f0017003c005c00b005300ac014c8230053151c014c37f005301b4014c1a5005300d4014c6c900531964014c84b00532e2c014c7cb005314c4014c5cf005300a4020c89b0083103c020cb9d00830ef4020c4cf008304a4020c16f00830834020c08100830384020c0ef0083030c020c65300830614020c2030083059c020c7fb0083068407d4029803e00a60158029801600a6411802986fe00a6036802996fe00a60078029806a00a632c802990b200a66a18029909600a65c5802981f200a63788029837e00a61ee802986ba00a60d28029812600a605e8029829600a60a280298a8e00a629880298dde00a619b8029973e00a63648029a08600a60208029a06200a643e80298cfe00a65c98029815a00a61028029810a00a62398029827a00a609d8029899a00a6316802980521e62020c01f00832dfc020c00f0083208c020c06d00830dfc020c6c900831964020c84b00832e2c020c5cf00830694020c21300830f74020c547008314c4020c7cb00830ef4020c4cf008304a4020c16f008303bc020c20f00830834020c07f00831b84020c0c300832e24020c2d1008314cc020c781050d00d60058035803e00d65bf8035801e00d6049803587ba00d61ae803582fa00d636e80358c0600d65be8035814600d610b8035808200d601a8045973a01165b480458a5601162248045973e01165c9804585c2011602280478862011e21c804786a6011e0a2804787ea011e0668302808b007c022cb7f008b003c022c3ad008b0e7c022c40b0ca500d60208035803e00d65bf8035801e00d60158035801600d64118035834a00d610680359b7600d61ee80358a8e00d6301803582c600d610b8035814600d61078035842600d675d80358dba00d65be80358d9a00d636f803582fa00d604980359be200d603680359c8200d641c803586ba00d680980359fa600d668b8035a08600d61de8035899e00d609480358fce00d62188035887200d60238035828a00d608e8035909600d642c8035912200d63778035834e00d65c580359a8600d65cf8035866e00d620780358c5a00d614e8035852e00d6148803582de00d61ca803581de00d639d8035a06600d60968035899a00d6070803586a200d633f8035819a00d60628035891e00d642380358ca600d63438035806a01161fb80458f7601166d080458da2011640b80459022011672d80458d6e0116097804591be3c52020c01f00832dfc020c00f008300ac020c00b0083208c020c1a500830834020cdbb0083083c020c21300833aec020c6dd00832df4020c60300831b34020c6df0083024c020c06d00833904020c03d008337c4020c3dd0083151c020c37f00830d74020d01300833f4c020cd170083410c020c023008301fc020c6e100830e84020c84b00831bbc020ce5d00830b44020c6e90083350c020cb8b00833a14020cb9f00830cdc020c0f900831eb4020c29d00830a5c020c64500831cec020c6f1008300fc020c12d0083191c020c1bf0083394c020c0d500830334020c0c500830cbc020c63b0083069c020c7bb0083378c020c35500830254020c36300830a94020c28f0083393c020cdc5008318d4020cddf00831954020c71500831794020ce4b00833c3c020c5f50083197c020c64d008316dc020cf0b00833ca4020c293008300d4020d031008321f4020c67f008309ac343403587ba00d600f803596fe00d6007803582de00d62678035825200d62668035887200d642385dc80570f74015c01f005700ac01acb9d006b002c01ac419006b00d4020cb7f0083003c020c6ed008301b4020c6590083212c020cb8b00831f2c020cb7300831ce4020c1a5014d00d600f8035805600d65ce803596e600d61ee803596fe00d60e280358a8e00d620c80358e72014a015c00b00572dfc015c02b006b2db401acb9f006b00d4020c01f0083003c020c6ed00831244020c0450fbd00d6015803596da00d65cf80358f3e00d6005803587ba00d600f803596fe00d600780358dda00d62a38035808a00d65c58035825200d642580358f360102015c79f0057002c015c3dd0057007c015cb7f0057003c015c02b006b00d407ec84b01fb216407ecb8b01fb1bb407ec88301fb1f2c07ec37f01fb1b2407ec54701fb076407ec5cf01fb14c407ec0fd021b0434093c14d024f1d6c093cb93024f082c3a1410d899e0436268810d80fe0436370810d85a203ca07ec1f701c103ce5c480f38a1603ce3c080f3850e03ce0cc830c81c31694070c5b501c32df4070cb9301c301741554035805600d61ee8035803e00d65bf8035801e00d6248854480571e7c015c00b00570f74015c01f00572dfc015c00f005705f4015c6d500571b74015cb7d00571bb4015c8830057024c015c37f00571344015c4cf005707d4015c547005704a4015c0350057212c015c85900572e2c015c5310057075c015c40700570a74015c29700570a44015c02b01c3049c070c12d01c32e4c070c2db01c30334070c0d101c301fc070c4ef01c32e24070c0e1050500d600f8035801e00d616b803581fa1b0a005c20f0017) (ReplayFast.packedGroup 6 0x84c07bc0b501ef2dfc07bc00b01ef2e0407bc4d301ef03dc086c20f021b0e0c086c6b3021b042c086c877021b2c64329410b96fe042e23f810b875e042e43b865281f32dfc07cc00b01f32e0407cc4d301f321e407cc87701f304a429140f7890203de00580f796fe03de5c080f7816a03de26980f781f203de06780f78c2a112a05acb7f016b002c05ac17d016b05e405acb83016b061c05acb7d016b169405ac0b501ef220c5ca40b5970202d65bf80b596fa02d630980b58bb602d605a80f781ee127207ecb6d01fb2e7c07dc3d90d2903e609480f98ca603e658d86d281e72dfc079c00b01e72e04079c7a301e71764079c61301e71694079c7e301e714b4079c50b01e7077407940f78a1603de32980f783c203ce0f281fa81df216c077c85701db007c5c04081909e02060408b8a81c3217c37240cd812203362f18440818b201c26640c38e0e2e2a05ec22d111902d65c080b58bb619ba056cb81015b06cc056c1bd015b181c42a40a7833a029e0d78b8281471e74051c5b3014724f4051c5d5044d0286787830481271d745c440899716022615380898ac2070a042cb8b010b2e7c042c395010b1edc042c561010b10f445f40818a5e122203fc8770d4901760058b8c80a7191c10c404185a20106435804190ca01063da8b8880471694011c05d16f9002e2c2800b8016008e1068b828017084c005c00b0047008c020cb750083007c020c0810083007c020cb7f0083002c020c00f0083008c020c8e900831694020cb7d008305dc020cb9300830104029c05300ff2dd403fc05d00ff26ac03fc20d00ff01fc042c37f010b01b4042c70b010b0f5c042c71f010b1c74042c717010b0e84042c6e1010b03dc042c6c9010b0b44042c6fb010b1ba4042cb8b010b173c042c361010b044c042c311010b04ec061407f8a8a0f72029c21300a7014c03fc00b00ff008c03fcb7500ff083c03f405380a6084a040c85708c1014e5c480538016014e00f805396fe014e007805382ee014e5c9805388fa014e011805391d2014e2d2805396fa014e4d5805380a6020626780818a260206286808189a202060d28081811202060408085973e021646680859716021629780858a62021612a80858f06021610f8085821602160ad808585e20d82040c00b0103008c040cb750103007c040c52901032e2c040c84b0169014e00f805396fe014e0058053801e014e011805391d2014e2d2805396fa014e0bb80539726014e02080539712014e23e805396ea014e4d580538a8a014e1e8805387c6014e1b080538f06014e10780538e46014e26680538706014e07b805390ae014e41a80539716014e12a8053815e014e0ae8053843e014e0a8810a8083007c020cb7f0083002c020c023008326ac020cb7500830f74020ca670083014c020c0410103106427f40538f3e014e1cb805396fe014e4d5805396ea014e380805380a602061c98081973e020656f808191ae0f7a020c79f00832dfc020c0230083002c020c3dd0083007c020c9ab0083003c020cb8900831064020c819008320fc020c3bd00831434020c09300830104040cb9f01030204042cb8b010b14c4042c2ad010b1e0c042c3b3010b140404240419712010629380418a52010615d80418f0601065c580418a020102049cb8901271e7c049c01f01272dfc049c00b012726ac049cb750127003c049c6e1012703dc049c2d101271ba4049cb8b01271e0c049c3b3012713f4042c297010b180c36440238046084a040c84b01d9014e29480538fbe072a020c84b0d85008e2c280238016008e01180418082014e5cf805396de014e107807e8083007c020c023008314a4020cb8b0083212c020c20f010d008e0118041841a2e0a011c01f0047014c011c0410047002c011c02301032dbc040c53b01032e2c040c52f010314c4040cb9d0103002c040c01f01032dfc040c00f010305dc040cb93010311f4040c1a501031344040c4cf010301b4040c37f01032e24040c361010304a4040c0ef01030834040c20f01031334040c78101030de4040c081010b030c042c6c9010b14cc042c5cf050d020600f80818dba02060ba808196fa02060a782f080472e74011c00b0047007c011cb7f0047003c011c17700472e4c011c47d004701b4011c4d10047133c011c37f00472e7c011c527004714a4011cb8b0047212c011c49100471b0c011c0230103180c040c7b301032e24040c36101032854040c4cd01031e0c040c8470e4d014e2a283dc8083083c020cb9d00832e24020c01f0083014c020c84b00832e2c020c52f008314a4020cb9f00832064020c4cf008314c4020c8590083002c020cb7700832dfc020c1b70083003c020c6e100830de4020c08100832e0c020c041010b0664042c509010b048c23c4081971602065ce80819032020600f808196fe02060b7808180160206007808182ee02065c98081971202065bb808186f202062a1808189a20206267808180da02061bf80818a620206297808186c2020609480818102021636480858b9e021607980858b4a02165be808581120216050808585e2021610f808585ee02162b28085819a0492040c00b0103007c040cb7f0103003c040c17701032e4c040c54301032ddc040c6dd01032df4040c1d70f51014e005805396ee014e1078382808f0dfc023c06d0cb1)) (q (ReplayFast.packedGroup 6 0x2060498b8080e32e2c038cb6900e32e7c038c2c700e3137c038c4dd00e32e2c038cb6900e3103c038cb9f00e3150c038c3b100e313e4042405382f62e2a012cb95004b0f643b1402389a6008e5bf80238016008e5c080238046009604080258dda00965ca802580e2009644d8025804a014e0be8053830e014e0bc805382e6014e0c480538972014e5be80539706014e10f80538902014e58b80538c26014e2ed80538252014e0bf80538a42014e2438053918a014e0aa80539726014e1b0831a804b002c012cb81004b008c012c84f004b3a14012c859004b390c012c03d004b03bc012cdf1004b2e2c012c7ad004b00fc012ce53004b195c012c071004b227c012cebb004b191c012c4d3004b2244012c6ed004b3d1c012cb95004b3504012cd17004b2dfc012c053004b033c012c685004b181c012c617004b096c012c405004b1f74012cd29004b08dc012cb89004b396c012cb83004b36ec012c6f1004b161c012c485004b18ec012c2a1004b06fc012c095004b36ac012c355004b378c012c01b004b3714012c2a5004b0d8c012c459004b116c012ce4f004b1c54012c32b004b18d4012ce4b004b1174012c655004b17d4012c267004b1794012c64d004b3c3c012c0a1004b16dc012c65f004b3c2c012c02501472db4051c62b173d00961b88025856a009679280259e7a009601280a39e82028e16a80a38886028e7e980a3a086028e80980a38c56028e5cf80a3866e028e5b480a38e7a028e16e80a3a066028e16780a386de028e39080a3821219fa029c00b00a72e04029c02300a7213c029cb8b00a701c4029c4d300a7152c029c52900a72e7c029cb6900a7014c051c3ab014711f41f6408b867a022e0df808b865e022e6f1808b86c6022e727808b8c6a022e32a808b8bca022e6d5808b9b8a022e6ef808b8e2a022e725808b8bea022e326808b8b6e022e785808b807e022e729808b8c76022e1aa808b854a022e01e808b8cae022e323808b9e1e022e32f808b8142022e149808b84d6022e167808b9152022a029c00b00a72e04029c02300a7410c029c84f00a72e2c029c4d300a7152c029c52900a70cdc029c07100a72e7c029cb6900a740cc029c67f00a73504029cd1700a72dfc029c57900a720fc029c3d500a7069c029c33d00a706fc029cb6d00a7404c029c3e700a703bc029c44300a73f4c029c89f00a73aec029c89b00a73a14029c85900a7390c029c03d00a737c4029c7ad00a700fc029ce5300a7195c029c6ed00a73d1c029cb9500a70204029cb9300a73c54029c0d100a70834029cb8300a736ec029c11300a716d4029c0a300a703e4029c32f00a72e24029ce5b00a7194c029cd2900a71a9c029cde300a71214029c63300a718bc029c63900a718ec029c9a300a7153c029c09500a7172c029c36300a736ac029c35500a70d34029c72100a7006c029ce4f00a7371402940f996fe03e600580f9970203e65c980f981a203e60c080f9832a03e678a80f9804603e682180f9909e03e65c580f989a603e62a580f98a5203e619b80f980e203e65cf80f996d203e681980f98cfe03e66a080f99a2e03e62bc80f9907e03e61ea80f9834e03e619e80f9837e03e65b680f9a02603e61f380f981de03e622180f99fa603e644f80f99d7603e644d80f99d0a03e642c80f99c8603e601e80f99be203e63d680f9807e03e672980f98cae03e637680f99e8e03e65ca80f9810203e608980f98b6a03e605180f9971203e672d80f98ca603e608580f9890a03e61d380f98c7203e631d80f9934603e62a780f99b7603e615080f99b5603e61aa80f98cce03e61a680f98cd603e639080f99bc603e66e280f99a4e03e61b180f9812a03e672780f98036014e31a805380a603e634380f9a01603e627a900880e3083c038c0f900e301c408ecb83023b008c08ec00b023b2e0408ec859023b2dfc08ec4d3023b1f9408ec259023b061c08ec4b9023b04a408ecb7d023b120408ec7e3023b2c6c369411396fe044e2af81138e9e044e12c81138312044e25c8113843e044e09481138902174a07cc4d301f3002c07ccb8101f3008c07cc84f01f32e2c07cc23501f308ac07ccb8901f302d407cc20f01f3084c1a74071804601c62698071801601c65c08071909e01c65c5807190b201c60bc80718fba01c647a807184c201c65c4807180e203e640980b585a202d643580b581ee1a4a011c023016b2e0c10640938bfa0f82011c0230127024c05ac0cf016b1f8405ac0b50849024e04980f9822603e605a80f9801603e65c080f9842603e624480f9907e03e63b880f9824203e60fa80f9841e03e60b180f98dca03e63a580f88127008c049c4d3012721fc049c113012702d4049c00b01272e04049c83f01271dc4049c1210127084c049c1f50127083c049c09701270274049c79b01270114049c0870127024c5cf41139716044e26981138426044e3158113973e044e1078044821b1b6435840f787aa03de1e580f7973e03de2b480f780a20842011c21300472dfc011c0f7004716d4011cb930047008c086c5a5021b2df4086c3e9021b02d4086c00b021b2e04086c4d3021b21dc086c47d021b0d84086c6d3021b148c086c313021b0404086c10d0227083c210410d89a604365b4810d961a04365cf810d8a920436069810d84ca0436302844a81ef) (ReplayFast.packedGroup 6 0x1d65c08075819e1dc2004cb9d0013000c004cb950013083c004c07f0013025c004c54b001301c4004cb9d00132dcc004cb6900132e54004c0030013083c004c07f0013152c004c4dd0013025c004cb7500133f4c004d0310013410c004c37d00130054004c00900eb01d404ec085013b390c04ec3dd013b0f5404ec3cb0037083400dcdbb00372e7c00dcb8b00370acc00dcebb00371eb400dcdf100373a1400dcd4100372e0400dc3ff00372dfc00dc1a7003501d6067807587ba01d65c0807581de1dc200dcb890037121400dce5b003715d400dcd17011500267428009971600260be80099c86002601e800987ba00266a08009970200261ea8009879600261f38009973e00261ff8009972a0026225800984c6002626e8009846e002611a80098466002611580098ad200261088009887a00261bb80099712002672d800981ea002627b8009820200261d48009890a0026322800985a200261458009859a00261658009851a00261598009819a002610f80099df6002636380099baa002669380099d760026004801b892a006e388801b8e1e006e386801b8de2006e323801b876a006e6dd801b821a006e0df801b83fa006e0ff801b8dc6006e197801b9be2006e6d5801b8d82006e112801b9bc6006e10b801b86c6006e6e2801b864e006e729801b9c9e006e6ef801b8022006e31d801b8c6a006e38a801b82ca006e1aa801b8caa006e725801b803601d615280758bca01d62fa807580ea0276786809d81420276784809d8c9a027632f810e812f2e5404bc003012f083c04bc015012f05f404bc087012f098c04bcb9d012f112c04bc4dd012f0f7404bcb81012f213c04bc07f012f0f5404bc3cb012f2da404bc09d012f08e404bc211012f025c5bf409d82fa0276109808d8dca02363cd808d90be02365c4808d81ea1682043cb9d010f0f74043cb81010f213c043c07f010f0f2c043c3e7010f2da4043c0cf010f1a7c043c5db010f084c043cb7d010f1b94043c54b010f034c043c2d1010f1374043cb7f010f025c07a407f973a01fe1ee807f879601fe1f3807f96d201fe5cf807f8a5201fe292807f971601fe03f8087810e02365ce808d96e602365b4808d973e02365dd808d8aea0236069808d96fe02365c9808d86c202360c7808d812e0236085821e810f033c043cb81010f213c043cb7d010f176c34f407f973a01fe5b4807f973e01fe2a1807f802a01fe5b9807f889601fe12f807f811a01fe0e0807f80fe021e2408087858a031203fc17d00ff149403fc6b300ff062403fc21f00ff061c03fcb7d00ff16ac03fc113172500561078015973a00565b48015973e00561ee80159702005603680158a960056294801597160056418801590b200561ea8015879600561f38015813a00565c48015814a00560c3801596fe005603f8015806a005610980158dca00564158015802a021e13280878ad6021a052c3dd014b2e04052c859014b0f9c052cb7d014b176c052c8c116fd0276380809d87ba02765c0809d90b2027610986e4810f061c043cb9d010f2da4043cb9f010f01b4043c54b010f14a4043cb8b010f15d4043c0d3010f2dfc043cb93010f025c043c4fb010f078c2114015918600565be8015970200565cf80158462005611780158cd20056338801584220056126801589f600562468015884e005605e8015959a00560f18015823a2e4a006cb9d001b0204006c999001b2b8c35c4003973a000e5b48003973e000e5b98003a086000e5ba80039e8e000e5ca8003a062000e207800391d6000e2a280038a8e000e5c580039d06000e03680038006003626f800d89ba0036721800d970200366a0800d807a0036427800d8ce60036378800d837e00365bf800d9a2e00360d3800d812a0036147800d836a003604e800d96fa00360c3800d814a0036040800d812200362f1800d842600362ea800d841e0036106800d83ea00366f8800d9d760036372800d810e0036102800d842e00363cd800d9b7600361c6800d90c6003637a800d9712003672e800d9b8a0036729800d83b60036322800d8c7600366f2800d8666003638a800d8c8e00361aa800d9c9e0036725800d854a003631a800d8bea003632a800d8c9a00362f2800d8b6e0036787800d8cbe003600a800d86c2003600680c98192114a052cb9d014b06f4052c1ab014b06e4052c24d014b034c052c263014b1684052c237014902765bf809d970202763f1809d8c2602762ed809d9332100204bcb81012f213c04bc24d012f020404bc091012f178c04bc213012f07d404bc087012f1e6c04bc09d012f025c39a408197020206427808082470844091c0d3024708e4402411d87720a6a089c361021502161ea80858762021604281138086044e0a4855280eb2e2c03ace8500eb1eb403a409384ce024e19d8206810f2e04043c84f010f083c0434081812602065c08081909e020604084008217127c085c46b099900965ca802586b20092051c9ab01472694051cfd3014709d405140a58e8a0292084c20f0213084c21040f99362169a051c34d0115027e1ec854680872e7c021cb8b008714a4021c3b100870214021c14900870504266400d96fa00365cf800d86c20036019800d813e0036021800d887a0036266800d8d5600361fc800d87fa003600685688127185c20040818c0e)))) (q (q (q (ReplayFast.packedGroup 6 0x117403fc27900ff121472e40758ac215a2018c19900632e24018c2d100631c04018c86b00630264080402b86fe00aa00ec213003b103400ecb8b003b020400ec119003b40cc00ecb9d003b3aec00ec031003b2dfc00ec00f003b1b0c00ec0ab003b002c00ecd41003b2e0400ec10d003b345c00ece41003b410c00ec20f003b1e6c00ec217003b081400ec20d003b042400ec6e5003b011400ecb83003b01fc00ecb9f003b0dd400ec6d5003b044c00ec6df003b19fc00ecdf1003b2df400ec0af003b3f4c00ec35d003b0ffc00ec129003b10c400ec3c9003b10e400ec083003b0fe400ec011003b103400ecb8b003b3a0c00ec673003b214c00ec851003b209c00ecb89003b01d400ec49d003b0bb400ec2eb003b3d2400ec7ab003b069c00ec569003b142c00ec01d01b3036408ec44f023b09f408ecac1031902be00580af970202be5bf80af801e02be44b80af96ee02be5c980af86b602be057811d915604763b1811d887a047624e811d904e092208ccb7f0233003c08cc03102330d7408cc6c30233002c08ccb810233083c08cc20d0233042408cc6e502332e0c08cc40f0233182408cc52b02332e2c08ccb7d02332e4c08cc82702330b8403a40f386fe03ca00ac4d3002b00541c740ab8f6602aa089c8f3170d036e5c580db9712036e11580db80a607ba06ac0d501b7036c0694089971602265cf80898a52022620680898546022608c8088821f1ba4087c70111f104365c3810d801e1962080c1990203087c080cb8902031c040ac40f9973e03e62b880f98f4203e6294887a819b2e0c066cc03019903ce1d6881c81db2e34076c859063103ae0078b7e81d33684074c0a71b45039e07780f281ab2e2c06ac2c3111101865c980618b720182069cb8901a72e2c069c241063d03364718b828193048c5c3400980122e7a062c2d105b101160228b8c817b2e3405ec84b0811029632c80a5833e1b0a007c615001f003c5c0409d8c6a027631b809d9cba0276725809d890a02760758714812f0a3c04bc251027102365c3808d971602361ca808d843e0236119808d83aa02362fc808d8552023606a8502810f03e45bf40858046021637680028103213c040c84b01d901fe0cd8e5c80eb14b403ac49d04fd01c61bf807189a60faa02cc9b10e6d00f6244803d813e000a018c06d0a890076378801d837e00760b2801d851e00760da801d871a0076729801d8c7600761aa801d854a007601e801d8c8a0076323801d847600766e3801d9bca00761b1801d9c9e007631a801d8caa00762f2801d9e1e007632f801d814200766dd801d83b600762eb801d8e2a0076191801d9c9600762f3801d8bea00761af80e88037390c00dc06d1c81005642c8b86801b3c34006cf05001b3c9c14c400987de15ca003c527000f0f3c2a64003973a000e5b9800396d2000e8188003a086000e1be800396ea000e7e98003972a000e001800787ba001e1e5800787aa001e00a80079c86001e107800780fe001e2a5800789ba001e003800980120036129800d810e0036042800d80e2006a004cb950013000c004c20f00132e74004c07f00132dcc004c3dd00132e04004c54b00131374004c01500132da4004cb9f00130024006c481001b0b14006c213001b1334006c43d001b0754006c751001b2e2c006cb89001b213c0704009972a00260018009802a002610780098012003603f800d801a00761b0801d9726007646e801d841a1aca006c3dd001b2e04006c00d003b075400ec751003b2e2c00ecb89003b213c00ec85f003b084c372400d973a00365b9800d8a96003626e800d96d200365cf800d887a003620f800d8d660036006801d89722dfa006cb9d001b1374006cb73001b2da4006cb9f001b10f4006c3dd001b2e04006c3d5001b098c006c00d003b084c00ec3cb003b023400ec79b0109003611b800d86fe00365ce800d96d200365cf800d91220036427800d97160036038800d846a00362b4800d8aee00361d4800d96fe003630f86b8800f2e54003c003000f083c003c009000f2e74003c07f000f152c003c37f000f01d4003c00d000f2984003ca97000f039c003c007003b2df400ec8b1003b0ba400ec187003b2e4c00ec059003b07cc018400d83da00365ca800d973a00365b4800d973e0036001800d8012003603a800d87320036077800d841e003603f800d8a96003626e800d802a0036006801d8ef60076547801d812e0076040801d858a00761b0801d882a00765c9801d91ba00761c0801d971200763a8801c810307c4040cb9d01032dcc040cb6901032e7c040c3dd010301fc040c54b01031374040c2df010301d4040c39901030dfc040c01501030f2c040cb7f0103020404ec24d013b266404ec5a1013b16b435c400d972a0036001800d80120036107800d80fe00362a5800d89ba00361bf800d813a00365bf800d973a00361cc800d81de00361ee800d96d200365cf800d96e6003600680a5971602960e78084801b03bc006cb9d001b2dcc006cb69001b2e7c006c69b001b0f4c006c2df001902765ca809d80060276107809d973a02761cc809d81de027603f809d87ba02762a5809d86fe0276162809d812e02761e9809d801a2dfa04bcb9d012f152c04bc4dd012f0f5404bc3cb012f2da404bcb9f012f2e2c04bc1cf011101d6077807587ba) (ReplayFast.packedGroup 6 0xaa018cb8d00632e0c018c6e5006300c40b8407196fe01c64d88071973a008a02ec03f1a81016e01f8b8080a7014c10f404f8f0218fa01fc21300b9004601f80118bd600463788011837e004619780119bc600461b180119caa004632b80118c8e004604a8011851e00466e280119bbe004638a80119ca2004631e801186aa004615280118d1a004603f8011812e004604e80118022013e326804f8caa013e027805b8b6e016e2f2805b85ea0a7a02cc6df120900a61ec802880830f541de403d872a1582016c0750711009e5c380278cf6171a00fc00f003f1e9c3614017801e0e3a006c47f001b11f4006cb83001b02645c94001800200361098b8c8017105c1c440058a52152a000c001000b002c5c040018426000675d8001841e000607780019be2000604080019d0a000682180018f5a000642c80019c86000600f80019a8200060138001804600065ce8001a0620006016800186fe000626e800189be000601e8001808200065c480019cba00061158001800a00068098001841a00063c48001842e00061028001970600066dd80018dc200061bc800180a6000610f80018bce0006000800d84c60036044800d830e0036294800d96fa00365cf800d866e0036043800d8fc600365bf800d9a2e003633f800d81461a1a000ce8500031eb4000c03f0003394c000ce5d000318ec000c35500030a94000c5eb0003195c000c64700030a84000cde300030d8c000ce4f000318d4000c65500031794000cf0f0003197c000c75f0003404c000cb89000340c4000d0430003033c000c06b00032dfc000c87d00032e4c000cf170003345c000c2ff0003041c000cf09000306fc000cf23000336ac000cdc50003377c000c7150003392c000c5f500031934000c5b700030004006cfd3001b1eec006c361001b003400bc10b002d00063af8001971200065ce80018bbe00064d580018ac60006087800191f2000616280018be600061608001854e000625f800181fe000606e800182a200060ad800183a60006039800182560002002c041000b008c002c081000b2164002c027000b00b4002c20f000b0dfc002c4dd000b2e74002c03d000b0164002c0cf000b2e24002c22b000b137c002c379000b014c002c21f000b1d7c002c06b000b0234002c199000b1cd4002c2c1000b0844002c3a9000b1464002c141000b001402dc07100b705c402dc05b01372dfc04dc50b0137269437c408d9712023626e808d86fe02365ce808d841e02365c1808d94ce023628c808d81e60236160808d819602360a3808d82b60236066808d96fa02362ba808d89960bc202ccb8900b308ac02ccb9d00b314fc02cc26300b32e0c02cc17d00b3299c02cc51900b30de406d4041804601065ce80418102010642c8041804e01060168041807a010626f804189ba01061098041841e0106370804180820166168805990d60166380805881131ebc1314059973e016621e805981ea01662a38059811201662b8805983d2016608b87ee807b103c01ec543007b083401ec03d17050106127804189ba01061098041841e0106370804185a2010643580418e0201060298041897e010610f8041973e01062068041860e0302016c20f005b2dfc016c02d00832e24020c22b0083165c020c55f0083097c020cb83008305f4020c1e900832eec020c18900830214020cb7d00830de4020c5a50083014c020c2a900831ad4020c54500830304020c5330e6900b60168041841a2e0a016c213005b083c016c085005b1b84016c86b005b18ac5cf402790b2009e0b980278466009e013802d973a00b62698260804f009c016c40f005b008c016c3d9005b0834016c0031705009e119802782e6009e0e6802781d2009e09a8027826e009e09980278426009e75d80278102009e74280278f5a009e07780279be2009e01f80278bd6009e42c80279c86009e72980278cae009e3238027803e009e6a08027841e009e8218027815e009e5cf8027866e009e370802785a2009e43580278082009e3b780278552009e5c480279cba009e08a80278e9e009e31d80279706009e6dd802789a6009e0ea8027811a009e1bf802789be009e1aa80278542009e8188027819e009e05980278e6a009e0fa8027854a009e6f180278cfe009e47c80279f82009e05380278136009e048802786c6009e1d680279c9e009e31a80278caa009e2f280279e1e009e05080278cbe009e1498027804e00b6240802d94da00b6533802d94c200b65c9802da02600b63fb802d85f600b6343802d9e1200b60168059864a01661b28059837e01666d580599b8a01666ef80598e2a016672580598bea016632680598b6e016613580599fa601664ce8059941e11b2016c3ad005b1de4016c05916fd009e5c1802785a2009e28a80278f72009e1d4802796fa009e1418027804e00b601680d98aea03660888314815f14a4057c7b7015f0b0c1a7409996fe0266007817681272e1c049c00f0fd5020e2b080f680ff00fc03fc6f100ff06fc03fc09500ff0a3c03fc1b500ff378c03fc36300ff395403fc23b00ff371c03fcddf00ff1c5403fce5100ff18f403fc35500ff0a9403fc5eb00ff195c03fc64700ff116c03fc32b00ff393403fc63700ff195403fc5e500ff3c3c03fc65f00ff028403fc09700ff024c03fc23b00ff116c03fc32b00ff)) (q (ReplayFast.packedGroup 6 0x6c003c00700232e54008c00100232dfc008c0950023003c008c0030023028c008c01500232da4008cb7300232e7c008c36100230834008c10b00232e0c008c06f002314ac008cb7d00230154008c011003f2e2c00fc62b003f14a400fc40f003f0e2c00fc02b003f069400fc3d5003f03cc00fc0ab003f110400fc79b003f11cc00fc2e7003f038c0614011800e00465ca80118036004602b801180c600460248011802a00465bf8011812a0046001801196e600464228011841a00465c1801180de0046720801196d200465cf8011805200466dd8011801e004629580119e2e004610980119d7600461ff80119fa600461ba80118002004605180119a2e004606680118102004604c8011803e00460438011888a00467418011843a004601b8011812600460138011961a004646880119be20046008844e806f000401bc827006f083c372401f808e007e015801f8e36041a00acb9d002b005400fc3ab003f11f42704015973a00565bf801588fa00561d58015801e00565ce80158da6005600a801f82fa007e1bf801f8002007e109801f899e007e00f8037973e00de1078044803f2e7400fc00f003f000c00fc09d003f000400fc801003f13ac00fcb89003f007c01bcb8b006f103401bc0f3088100be5cf802f815600be413802f971600be294802f881a00be25f802f871200be1ea802f820615a2014c7ad00532e2c014cdd70053083c036401b80062e1a003c20d000f2e0c003c3d9000f0254003c003000f2e1c003c00700370d8400dcb7f0037003c00dc01b00532e74014c06f00532114014cb7300532da4014cb7d00532e7c014c2e100530154014c08f00531644014c10b00530074014c34500530dfc014c0fb023d006e5bf801b88fa006e014801b8316006e50a8652800f000c003cb87000f0004003c01b000f1d24003cb7d000f1ea4003c361000f023c003c2e1000f0d04003cbf1000f001c017c067005f015c017c04b005f0124017c02f006f2e7401bc845006f2da401bc439006f2e7c01bc11b006f084c01bc09b006f007401bc157006f0dfc01bc277006f03ec185402f96fa00be047802f80aa00be170802f86c200be23e802f863a00be17e802f805e00de01b80398072010e0be8043823e010e0678043802a010e0af804381fa22aa00dcb870037001c00dc001003702bc00dc37f0037006c021c06f00872e74021c47d0da5006e0008748800f0d84003c067000f015c003c04b000f0124003c001000f0eb4003c3ab000f0b8c003c749000f2e74003cb7d000f2da4003c7a9000f0b84003c08f000f2e7c003c341000f084c003c01d000f2fc4003c09b000f0dfc003c157000f03ec003c007003709dc1854003841a000e038800389be000e26e80038426000e0118003973a000e00080039706000e03f8003841e000e1c18003808a000e37280038006006e5cf801b85a2006e1ae801b8036010a03fcb7300ff000422a407180e201fe1068b8280e3021404a406f821e03b2036c01b00d72e1c035c00100d72dfc035c00f00d714ac035cb9300d7084c035c6e500d720ac035c82500d7028c035c0a700d700945be401b819a006e011801ba062006e038801b812a006e042801b8006006e5b9801b96d2006e5ba801ba086006e26f801b89ba006e109801b80da006e00d806b86fa01ae7e9806b889201ae75d806b86ba01ae1ff806b813e01ae1ec806b841a01ae207806b821601ae292806b88a601ae6dd806b9d0601ae10f806b816e01ae0b9806b83a201ae11c806b819201ae131806b96fa01ae035806f80de01fe073807f9a2e01fe680807f864a01fe6f8807e80e301c404a4077800222b2038cb9300e30004038c21300e31b94038cb7300e30214038c02300e3000c038cb7500e30f64038c25700e30d74038c44900e301b4038c4dd00e3137c038c37f00e32da4038ca6d00e30b44038c85f00e32e24038cb7f00e314ac038c07100ef12e403bc0cf00ef1ae403bc5a100ef1d4403bc26300ef0ea403bc2b100ef10f403bc08900ed044e3f48b88822318ac5c5410f970e043e585810f85c6043e1068b82821314a42a640eb81d604a2083c8270dc901465c58051973e01460008051814601460e7805180a2030a01fc001007f2dfc01fc00f007f00fc083c0a1020f0264074409d841a027604e8b8280a32e7c028c3f500a101762c6843280b7000402dc20f00b7084c1c1401180ba004200ac01500b503b6089805a80ff017403f40ad81da016a01fc03f0159030e061805a8117016c045c05d011501e602e8078820301740df40ff912e016a07bc85300b503d6478805a81e7048402d40ef807e16a2074c8cb00b5036e454805a81b3219c02d40cd8ce6016a065c03f0f250306354805a8167150402d40af8306016a053c46300b5028e01f849c814300fc352409d857e016a04dc03f02a50266338805a812f00fc351400b8a86002a04ac001012b083c04ac2130841023601f808d8a1602360f2808d90ea02360ee869e811315b4044c22d011308bc044cb9f0113087c044c569011304fc3d04081807e020602d8081893a0206338832880030204000cb8b0003016c000c859000300045c3408796d2021e3158b9e810714a42a54075971601d65cf80758a52020a016c02d173d01ce02d807390b201ce5bf8073801e01ce3cd80738492) (ReplayFast.packedGroup 6 0x3c009c5c5014100460068011841a00465c1801180222dfa006cb8d001b0004006c20f001b0034009c045173d003600d800d801a004e009801789d2005e273801789d6005e5c48017802e007e268801f899e007e108801f971a007e000801f841e007e3cd801f8dca007e43c801f8e02007e01e8b8a802f2e3400bc001002f083c00bc045002f1b9400bc879003d004e5c680138002004e0118013970e004e3cd80138036004e10680139706004e07580138a46004e270801386fe004e2688013812a004e58c80138046004e5c380138002004e5bf8013801e004e04980138042004e2f98013809e1a5a006c00d002708345c1400d971a0036011800d970e0036075800d802e003600680138002004e1bf8013815e004e5be8013802600b60e3802d890200b6003802d841e00b610b802d840a00b6263802d88fa00b6219802d972600b63b6802d8a0e00b60c8802d80f600b626c86b2801b2e34006c023001b00345c34017971a005e0118017970e005e0068017971a005e0008017841e005e02280178026005e5c680178046005e5c3801781d6005e263801788fa005e00f80178862005e5c9801787ce00fa009cb8d00270004009c20f00270314009c04500271b94009c013002f130407c40138062004e1078013971a004e0008013808a004e0628013882e004e00980179716005e08480178a52005e0e9801789a2005e284802c80272e34009c0010027083c009c02300272e1c009c6e50027217c009c879002700c4009c04d00270314009c0690027071c009c007002700d4009c37f00271344009c0af002715a4009cb7d0027135c009c013002f2dfc00bc09b002f01ec00bc0170067055c019c17d00670194019c03b006700cc0304035882e151200ec01d172900c61078031971a00c60008031808a00c63728031818a00c60348031800e00c61028031898200c63b680f880572dfc015c00f0057345c015ce5d00572e24015c3e7005702fc015c0a1005720cc015c1970057064c015c827005720dc015c0d300570354015cb8b00571f14015c169005706a4015c7ad005712ec015cda30057022c015c0e900570344015c1b90261006e107801b971a006e000801b808a006e1e5801b841e006e5c6801b8006006e5c3801b803600ae05c802b816200ae000802b973e00ae2b4802b80b600ae3cd802b8dca00ae245802b8a9a00ae1bf802b96fe00ae007802b805600c60188035973a00d62078035971600d600e8035904e00d60518b948063000c018cb8700630004018cb7f0063003c018c02b006302ac018c0c70063133c018c07300a5006e5c6801b8002006e37486e480230dfc008c4d3018100262428112800f0024003c095000f084c003c01b000f0044003c003000f2e1c003c00700632e4c018c0010063019c018c0570063012c018c04900632dfc018c00f006316d4018c52b0063194c018c3ad00630234018c9970063268c018c091006300c401ac03f006b032c01ac0ef006b2e5401ac69d006b0d7401ac09b006b10e401ac339006b055c01ac11b006b09dc01ac035006f00dc01ccb790073007401ccb7b00730dfc01cc649007303ec01cc0f1070d00de1078044806b000401ac213006b2e7c01ac20f008900c65c3803196fe00c60078031800200c65ce8031842600c60108031973e00c6107804480432e2c010c0410043084c010cb8700430004010c08300431034010c529004300ac010c3d90043083c010c0ab00432e54010c04500a1006e1068b828023004400dc20d170500460018011970e0046003801181fe2e4a004c00900232e74008cb730129002600480119712004604a8011842600465b980119846004600d8011973e00460118011970e004600080118dca004616880118e02004642f8011802200865c1802181d60086010803189ce00c61c88031827e1382010cb8b00432e7c010c01f0043133c010c395004301d4206401f9716007e0418b9e80230004008c21300231b94008c85f00232e2c008cb9f0023004400fc083003f2e7c00fc4e7003f217c00fcb8b003f1c0400fc2d1003f008c00fcb87003f000400fc37f003f133c00fc395003f02a400fc0d916fd00460008011804600465c3801184260046372801190be00465c580118e0200461688011973e004645c801187220046008801f8ac2007e0e6801f82c2007e23c801f89c2007e28f801f96fe007e1d6801f81d6007e267801f801e007e02f80308023217c008cb8b002315a4008c4d10169002604a800984260026611800996e6002600d8009973e00260118009970e0026003800997260026000800989d600263728009806a002600f8009834600260048011804200460b8801188ea00462378011802200de06e803796fe00de00780d080232e7c008c4eb002311ec008c28900231134008c7010023004401bcb8b006f22e401bc4d1006f08fc2b4402183460086010803781ea00de23d8037901a034200fc095003f308c00fc01b003f2dcc00fcb8300132e7c004c4eb0013084c004c02300132e1c004c001001303ac004c6e5001300d4004c51d0013002400fc37f003f134400fc0d7003f2dfc00fc00f003f1b0c00fc7f90a01006e5b68094802b2e2c00ac529002b02cc0d6401185a20046380801190be00463498011917200465c5801187aa004601e8568800f))) (q (q (ReplayFast.packedGroup 5 0x1e004800786fe001e003801180b600463cd80118dca0046001801190be00465c380119716004610b8011840a00463808011881e00461f380118022004e3b680138ae2004e02e801396fe004e253801381b2004e5d0801380fa1352008cb8b00232e1c008c1d3002302a4008c2a300231b14008c10500231bf404b400d971a003600d800d800a0036004800d86fe003605d800d802600365ce800d970e0036008800d841e0036056800d96e60036106800d970600366dd800d801a005600b8015875a005600f8015802a006672d801996d200665cf80198a52006604f80199e8e00665ca8019881e006620980198f5a00661ff8019a0620066821801986fa00667e980199c82006600080199d7600663cd80198dca006606f80198bd2006642f80198422006606d80198d72006674280198ac2006600c80218de2008653080218fea00860b28021820201e200acb9d002b2da400acb9f002b14a400ac09f002b2e5400acb87002b000400ac2c7002b037c00ac211002b2dfc00ac00f002b03dc00ac0150145007e5c6801f8002007e0708b8a802f2e3400bcb87002f2e7400bc0ad002f2da400bcb9f002f0ffc00bcb73002f40c400bd043002f0df400bcfd3002f390400bc0bb002f0eb400bc37f002f000400bcebb002f2e2400bce5d002f20cc00bcb7f002f345c00bc00f002f030400bc10d002f024c00bc6e5002f14ac00bc0a5002f194c00bcdf1002f1c3400bc02b002f368c00bc029002f103c00bce830115004e5c68002802302545c64009841e00265c68009800200260048011808a2e7a004c62b00130014004c20f00132e34004cb8b00130044004cb9d00130834004cb83001301fc0044011973a00465b4801190ca01da004c00900230f542a2400d80de016a004c01b00130034004cb890013083c004c00500132e74004ce5d00130834004cb83001336ec004d0310013410c004c37d001320cc004ce8300132e2c004cb8d0013000c004cb87001302b4004c3ff00133f4c004ce4100130004004cebb00132dfc004cd17001301ac004c0950013003c004c6e50013375c004c06f001314ac004c05900132df4004cb9300130094004c1e30013028c004c0090023209c008c08b0023009c6f8400d841e00365c6800d800a00365ce800d80020036072800d973e00360068011810e00465c5801190be1b92006cb8d001b000c006cb87001b02f40884005971a00160008005841e0016002800d808a2e7a002c00d000b2e34002c011000b1514002c023000b083c002c3e7000b0014009cb8b00272e34009cb8700270004009c6e500270834009cb8300271b54009cb7f0027) (ReplayFast.packedGroup 3 0x2e5c3800b86fe002e000800b801e002e049800b8156002e0058013881e004e5c58013904e004e051801c80172e7c005c3e7001702fc005c5430017002c009c0a1002713ec009c827018500365c6800d800a00365ce800d802200365b4800d973e0036001800d970e0036000800d841e003618c800d800e00365c4800d801a004e004801386fe004e3508013972a004e5bf8013801e004e04980138dca004e05180138156004e4138013805e004e5c5801389f6004e2948013881a004e05f80c280232e34008c0010023083c1c14007971a001e0008007841e001e0028007973a001e18c800781ca001e5cf8007801a)) (q (ReplayFast.packedGroup 1 0xe3cd8003801a000e0028003971a000e5ce80038022000e0008003841e000e00380039712000e00480038dca000e5bf800396d2000e5cf80038006) (ReplayFast.packedGroup 0 0x42600065c680018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1000000000000000010000010000000120021002000000001102200001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000000000010000010000000120021002000000001102200001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1000000000000000010000010000000120021002000000001102200001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 45, 49, 56, 60, 97, 108, 113, 125, 128, 160, 184, 252] 0x1000000000000000010000010000000120021002000000001102200001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 24 ≠ false
    have hv : Q7.OrbitH7.ext p d 24 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 54 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 62 ≠ false
    have hv : Q7.OrbitH7.ext p d 62 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 80 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 15 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
