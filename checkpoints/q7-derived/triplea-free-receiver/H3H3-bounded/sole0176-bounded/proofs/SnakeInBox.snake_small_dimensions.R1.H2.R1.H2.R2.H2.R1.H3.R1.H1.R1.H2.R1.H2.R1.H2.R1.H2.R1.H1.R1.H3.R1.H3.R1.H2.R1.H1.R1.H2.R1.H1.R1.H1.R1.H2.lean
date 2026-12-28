import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x157ea8290)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xf61742d853) (leaf 0x1c228430821))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1d639c71863)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1c437867) (leaf 0xccd92242))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x17627c4d81b) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1857032aa)) (leaf 0x2023045c8a1)) (.fork (leaf 0x1c61ac31823) (leaf 0xb45612c0))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1e23bc7386f)) (.fork (leaf 0x1a625449883) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c236464899)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x15a2ac5182b) (leaf 0x134e6227c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x16f6d729e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfe1842f81f) (leaf 0x1722d44c895))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1101e9)) (.fork (leaf 0x13222443885) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1b235469895)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xd75a7248))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1c62cc558a3) (leaf 0x12b64f278))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d21c434829) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x13225c43817) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1fe3846f89f)) (.fork (leaf 0x102a03) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 47 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [16, 48, 80, 112] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(inc h 60 7 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(inc h 54 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [48, 63, 15] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 35 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [56, 20, 116] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x14c8e8)) (leaf 0x17e2ec598ab)) (.fork (leaf 0xfa1842e84d) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1de39c718a7)) (.fork (leaf 0x18a29444885) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21bc36869) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1c23045089f) (leaf 0x126e4648a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x2bb)) (leaf 0x19a32462885)) (.fork (leaf 0xee19c31827) (leaf 0x11c808))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x3283505a09c12a24842014) (leaf 0x10f617268)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1f636c6989b)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe214426811) (leaf 0x4e01c)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002403004) (leaf 0x17a6ed2a4)) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xc21742c851) (leaf 0x2023e4708d9))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ee35c69897)) (.fork (leaf 0xfa1d42a835) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x19616c2580b) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x3483905a0ac15029451024) (leaf 0x12fe584ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21b43584d) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23dc7a8b9)) (.fork (leaf 0x1422644b819) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1c23746c8d1)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x11e22c0780b)) (.fork (leaf 0x16a2cc4a835) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 46 [48, 38, 62] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(start h 5 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(low h 74 [73, 78, 66, 90, 106, 10] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 12, 36, 68] (by decide)),(inc h 57 6 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 48 [46, 44, 40] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 5, 101] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 114, 18] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 124 [123, 122, 92] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 112 [110, 108, 104] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x15e6b5294)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x820fc1e83b))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea394718a5)) (.fork (leaf 0x11621441803) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de33c6388f)) (.fork (leaf 0x1de1c43782f) (leaf 0xd0599244))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x14227c4d88f) (leaf 0x124e42482))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x18c711620)) (leaf 0x400608be1702c050040)) (.fork (leaf 0xca18c22825) (leaf 0xb7567236))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1131ef)) (.fork (leaf 0x13225449885) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1be3746d8d3)) (.fork (leaf 0xf21d434859) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023f47c8c1)) (.fork (leaf 0x1622b45588d) (leaf 0x13866927e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x173ee05be)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xc217c2e859) (leaf 0x1f23dc5c8b7))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1f63ac718cb)) (.fork (leaf 0x19226444809) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235c698c7)) (.fork (leaf 0xfa1e43a855) (leaf 0xd95ab354))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16a2b452885) (leaf 0x12d6534a4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1b232462849)) (.fork (leaf 0xf61bc35863) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x116a2b)) (.fork (leaf 0xfa1d43685d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x9211404805)) (.fork (leaf 0x1762dc59893) (leaf 0x1458da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 49 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(prev h 62 7 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(prev h 55 7 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 48 [47, 46, 44] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 100 [98, 108, 36] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(conC h 10 (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1696cb29a)) (leaf 0x1762cc5583b)) (.fork (leaf 0xfa1742681d) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3105209411822042882) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1e234464851)) (.fork (leaf 0xe21b434851) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1121a1) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ca33462845)) (.fork (leaf 0xe21a432829) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13e2644b893) (leaf 0x112e1e26a)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1fa3746685d)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x64048)) (.fork (leaf 0x17e2bc5588f) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1548f8)) (leaf 0x1822fc588a1)) (.fork (leaf 0x380400610bc17028020) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15e23c4580f) (leaf 0x108e0a412)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f23646b859)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x12689c))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x19a32c4584b)) (.fork (leaf 0x2d83b03e06d0d41902602c) (leaf 0xc958b240))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1f23d46c8b9)) (.fork (leaf 0x1b22844c819) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0x1560bc15823) (leaf 0x1c236450861)) (.fork (leaf 0xfe1dc2f83f) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0xc216424819) (leaf 0x420740c815)) (.fork (leaf 0x17e2dc59897) (leaf 0x153ea053e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 52 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(low h 54 [53, 50, 62, 38, 22, 118] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 124 [122, 108, 92] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 85] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x15b6af55c)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xbe16c2981b) (leaf 0x16a2cc1a833))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x12621c42883) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1c43784f) (leaf 0xced96242))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x188f0a612)) (leaf 0x1822c450841)) (.fork (leaf 0xda19431845) (leaf 0xb65652c8))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1a62cc4b893) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1f236464899)) (.fork (leaf 0xf21dc3a859) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023fc788c1)) (.fork (leaf 0x1d62b45588b) (leaf 0x13666527e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1508f0)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0x1be1fc2f85b) (leaf 0x1f23645c899))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1da3ac718ab)) (.fork (leaf 0x19226444885) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ea354698c5)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xd85a9350))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12c6514a0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1ce32463847)) (.fork (leaf 0xde1b435863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16e25c49887) (leaf 0x11662526c)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x1fa1f43d875) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1201c02803)) (.fork (leaf 0x1762d4598a3) (leaf 0x148e8a288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(prev h 48 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(prev h 61 7 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11406805) (leaf 0x14d86a)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0x1ba1842e81d) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1f23c4748e7)) (.fork (leaf 0x3105209411021441004) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e2384688cd)) (.fork (leaf 0x1e21c437869) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xca15422805) (leaf 0x1121fb)) (.fork (leaf 0x1c230450891) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x19231442845)) (.fork (leaf 0xe21a433829) (leaf 0xbb56f2dc))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fa3e47a875)) (.fork (leaf 0x10f195) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfe1f43d85b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xe218428811) (leaf 0x5d03a)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13f6774ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x17d6f32a6)) (leaf 0x1822fc5c8b1)) (.fork (leaf 0x1c21842c821) (leaf 0x119882))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a2b446885) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23646b899)) (.fork (leaf 0x108175) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x16e29c51827) (leaf 0x130e5a4b2))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x19e3346584b)) (.fork (leaf 0xfa1c43684d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23dc74879)) (.fork (leaf 0x1b22844c895) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c237468861)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0xf35df258))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x15e23c1780f)) (.fork (leaf 0x16a2944a835) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 34, 66] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 46 [48, 14, 110] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 56 [55, 52, 120] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(bitC h 60 1 2 (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 58 5 (by decide))⟩,(up h 96 [95, 92, 88] (by decide))⟩,⟨(up h 48 [44, 16, 112] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1616bb296)) (leaf 0x1822e45a899)) (.fork (leaf 0xba16c2681d) (leaf 0xda19426845))) (.fork (.fork (leaf 0xe20c414811) (leaf 0x1d239c718c7)) (.fork (leaf 0x3043085109211421841802) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c2344678cd)) (.fork (leaf 0x10416f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1be27c4b88f) (leaf 0x125e44486))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x2b3)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd219c31827) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1e23bc688b1)) (.fork (leaf 0x1aa2644a885) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1be36c698cb)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023e4788c1)) (.fork (leaf 0x1da2b45588d) (leaf 0x13a66d280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x1776e72a2)) (leaf 0x1fe3045f83f)) (.fork (leaf 0x1c21842f859) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19623c45883) (leaf 0x105603404)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xf21d42a835) (leaf 0x12589a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x15a29442825) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xf61ac3182b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x10d1f7)) (.fork (leaf 0x1b22644b895) (leaf 0x119e2c26e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c237c6e861)) (.fork (leaf 0x1fa1f43685d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x11e21c07807)) (.fork (leaf 0x16a2cc52895) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(inc h 50 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(start h 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(inc h 56 7 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩,⟨(up h 48 [47, 44, 112] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 112 [111, 110, 48] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x16c6d129c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1be1842f85b) (leaf 0x19231444885))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1f23a464869)) (.fork (leaf 0x14e23c43883) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1b635c69853)) (.fork (leaf 0x1e21c436831) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x10c145) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1c629451883) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1131c5)) (.fork (leaf 0xf21c434829) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1111f5)) (.fork (leaf 0x16e27c4c897) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x7c078)) (.fork (leaf 0x1822c456891) (leaf 0x1438d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x181efc5f6)) (leaf 0x1822fc50841)) (.fork (leaf 0x1c61ac32863) (leaf 0x11a804))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1622844888f) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfe1dc33837) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1762bc568ab) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x1a23344684d)) (.fork (leaf 0xfe1c43786b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x10613f) (leaf 0x1f23a46c879)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0xf216424819) (leaf 0x14226410819)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(inc h 53 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 111] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(prev h 59 7 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x15a6ad558)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xbe16c2984b) (leaf 0xe21a418829))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1d638c51863)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21bc3382f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x18210418821) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x17626c4581b) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1887092ac)) (leaf 0x2023045c841)) (.fork (leaf 0xd219431825) (leaf 0xb55632c4))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1a626c4b893) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1f23846c859)) (.fork (leaf 0x106a0b) (leaf 0x12789e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13f84e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x1706d929e)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1822e450899))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1161e9)) (.fork (leaf 0x19226444887) (leaf 0x1015fb260)))) (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xd7da834e))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x2023f47687d)) (.fork (leaf 0x1c62cc51883) (leaf 0x12be5049e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1ae32463847)) (.fork (leaf 0x1d21e434829) (leaf 0xc057923a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16e2644b817) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x104a07) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x16e2d459893) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(prev h 48 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(inc h 61 6 (by decide))⟩,(up h 96 [92, 128, 32] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(inc h 54 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a03404805) (leaf 0x1656c3298)) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1ba1842e84d) (leaf 0xe21b42884d))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ee39c718a7)) (.fork (leaf 0x3105209411822042804) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1a233464891)) (.fork (leaf 0xe21bc36831) (leaf 0x123896))) (.fork (.fork (leaf 0xca13422805) (leaf 0x10ea1b)) (.fork (leaf 0x1c230450899) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2bf)) (leaf 0x1aa32462885)) (.fork (leaf 0xf21c434867) (leaf 0xbad6e238))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x3283505a09c13025449014) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fa3846e8db)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe218428849) (leaf 0x5602c)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13e6754e8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x153876)) (leaf 0x1171bf)) (.fork (leaf 0xc216428821) (leaf 0x2023fc7c8f7))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x19a2b44688b) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1c23646b8c9)) (.fork (leaf 0xea1942a835) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x10714b) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x10f1a5) (leaf 0x1306594b0))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1b633c668cb)) (.fork (leaf 0xfa1c436865) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23dc748d9)) (.fork (leaf 0x1422644a889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1c23746c861)) (.fork (leaf 0xfe1ec3783f) (leaf 0x12c828))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x12223c0880f)) (.fork (leaf 0x1ea2e45a835) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 66] (by decide)),(inc h 51 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 46 [48, 38, 110] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(up h 56 [55, 54, 24] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(start h 7 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(low h 74 [73, 76, 78, 90, 106, 10] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(pinD h 58 0 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨(up h 48 [44, 40, 16] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 112 [110, 108, 48] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x14b866)) (leaf 0x1f23045c8b7)) (.fork (leaf 0xfa1842e85b) (leaf 0xfe1ec1f83b))) (.fork (.fork (leaf 0xe210418829) (leaf 0x1de3a4738e3)) (.fork (leaf 0x12621441803) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1de1fc37867) (leaf 0xd159b244))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1be27c4d88f) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x158900)) (leaf 0x400608be1782e050040)) (.fork (leaf 0xde1a433863) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23bc768d1)) (.fork (leaf 0x16a25449885) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1f21e43a859) (leaf 0x1288a0))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023f4708c1)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1408d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1766e52a2)) (leaf 0x1fe3045f8af)) (.fork (leaf 0xc217c2c851) (leaf 0x2023e4608b9))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1d638c658ab)) (.fork (leaf 0x19623c4688b) (leaf 0x104e02262)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235c69897)) (.fork (leaf 0xf21d432855) (leaf 0xd9dac356))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x16a2b452825) (leaf 0x12de544a6))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d234464889)) (.fork (leaf 0xde1ac3182b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13225c4a889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c237c6e8d1)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x3a05406805)) (.fork (leaf 0x16e2cc51893) (leaf 0x14c69128a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨(up h 46 [45, 48, 62] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 63 1 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(inc h 56 5 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 48 [47, 44, 40] (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 112 [111, 110, 104] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 89 [91, 81, 73] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x14e8ec)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xfe1842f85b) (leaf 0x1fe3bc3f86f))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1f23a472869)) (.fork (leaf 0x18e23c44887) (leaf 0xfddf425e)))) (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1151d1)) (.fork (leaf 0xe21b428831) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x105145) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1c62ac528a3) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3883906a0cc18a30842044)) (.fork (leaf 0xd219424829) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3d45a875)) (.fork (leaf 0x16e2644b893) (leaf 0x11361f43c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1151dd)) (.fork (leaf 0xfe1ec3585b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x73)) (.fork (leaf 0x17e2bc5388f) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1816fb5f4)) (leaf 0x1822fc58841)) (.fork (leaf 0x380400610bc1702c050) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fa3b45686d)) (.fork (leaf 0x1422444788d) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23846c8d5)) (.fork (leaf 0xf21dc2b837) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x34c3985b0ae15029c51026) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1ba3346588d)) (.fork (leaf 0x10716d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x2023e4748d9)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x1c234450861)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0xf21842c819) (leaf 0x7a0d40e815)) (.fork (leaf 0x16e2cc53897) (leaf 0x1546a1540)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 63] (by decide)),(cycle h [55, 63, 119, 127] (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 3 (by decide)),(bitC h 39 1 4 (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(prev h 59 6 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 115, 19] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x14a8e4)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xb614c2581b) (leaf 0xfa1d41e835))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1d2394718a5)) (.fork (leaf 0x12622c42883) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x19e32c6388f)) (.fork (leaf 0x1de1fc3886f) (leaf 0x122814))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x11419b) (leaf 0x124641274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1578fe)) (leaf 0x20230450841)) (.fork (leaf 0xea19431845) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x1a62cc4d893) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1b23244c859)) (.fork (leaf 0xf21dc34859) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x2023f47c8f1)) (.fork (leaf 0x1d62b45582b) (leaf 0x13766727e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x1736df2a0)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1be1fc2f857) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1de3ac718cb)) (.fork (leaf 0x19222442809) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xd8daa352))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x15a29451825) (leaf 0x12ce524a2))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1d2324638c5)) (.fork (leaf 0xda1ac3184b) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e27c4b817) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x3bc3806f8da1ac3384f05e)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x10a20c02803)) (.fork (leaf 0x1762d459833) (leaf 0x149e8c288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(pinD h 49 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(inc h 33 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(inc h 55 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 100 [99, 98, 116] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1686c929a)) (leaf 0x1762cc5589b)) (.fork (leaf 0xba1542681d) (leaf 0x1f23643c859))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e2384688c9)) (.fork (leaf 0x1e21c437851) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x18a19422805) (leaf 0x2023f47d8f5)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1aa33462885)) (.fork (leaf 0xd219c24829) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x114195) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x43)) (.fork (leaf 0x1622bc5588f) (leaf 0x1428d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x17e6f52a6)) (leaf 0x2023045f8b9)) (.fork (leaf 0x380400610b816028020) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1fa3b47286d)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x108609264)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235c64899)) (.fork (leaf 0xfe1e43b857) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x1ce2dc53887) (leaf 0x13165b4b4))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1b63346584b)) (.fork (leaf 0x1da1c43684d) (leaf 0x120810))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23d4748b9)) (.fork (leaf 0x1b22844c889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1c2364688a1)) (.fork (leaf 0xfe1dc3783f) (leaf 0xf3de03be))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x3a06c0a813)) (.fork (leaf 0x1ea2d44a835) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 52 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [50, 2, 98] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 58 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 118 [114, 126, 54] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 83 [91, 67, 115] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 124 [122, 116, 92] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1626bd296)) (leaf 0x1f22e45a899)) (.fork (leaf 0xc21742a84d) (leaf 0xc216428849))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x12a23442883) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e2344678c9)) (.fork (leaf 0x108a0f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x126645488))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x2b7)) (leaf 0x1aa334648c5)) (.fork (leaf 0xde19c31847) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1e23b4748b1)) (.fork (leaf 0x1aa2d44c895) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be36c6989b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x42004)) (.fork (leaf 0x1da2c4568a5) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1528f4)) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1c21842f851) (leaf 0x1c2374688cd))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19626c4788b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee35c698c7)) (.fork (leaf 0xfa1d432855) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x1ca2d452825) (leaf 0x12f6574ac))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xc4581300))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1141f7)) (.fork (leaf 0x1422644b889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c237c68861)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xf15db256))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1322240c809)) (.fork (leaf 0x16a2cc52835) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(inc h 50 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 66 [65, 70, 74] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(start h 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 48 [47, 40, 112] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x14f86e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1be1842f857) (leaf 0x19a31446885))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3d03e0780e91cc39054068)) (.fork (leaf 0x14e25c47887) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b634c49853)) (.fork (leaf 0x1e21c434851) (leaf 0x124818))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x1c62cc538a3) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21a424829) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x16e2644b887) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe3846f8d7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1822c456831) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1558fa)) (leaf 0x2023045c8b1)) (.fork (leaf 0x1c61ac33863) (leaf 0xb3d60234))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1a625c4a893) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc2b837) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1762b4558a3) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x19a3144684d)) (.fork (leaf 0xe21bc3582f) (leaf 0x121812))) (.fork (.fork (leaf 0x820fc1e831) (leaf 0x1f23645c879)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1d639471863)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x1b216424819) (leaf 0x820f41081d)) (.fork (leaf 0x1ee2dc53897) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(pinD h 54 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [48, 43, 111] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 116 [115, 114, 120, 124, 84, 52] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 24] (by decide)),(up h 124 [108, 92, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x157ea854e)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xba16c2981b) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ce38c51863)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xf6de625a)))) (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21bc3384f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17626c4981b) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x15687c)) (leaf 0x1822e450841)) (.fork (leaf 0xea1a432863) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1a62cc4a893) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f23846c899)) (.fork (leaf 0x105177) (leaf 0x12781e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1762b45588b) (leaf 0x134e624c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x16fed829e)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1be1fc3085f) (leaf 0x1722dc4c897))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1131e9)) (.fork (leaf 0x19222443885) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ba354698c5)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19216424809) (leaf 0x2023f47a87d)) (.fork (leaf 0x1c62ac51883) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1ae32463887)) (.fork (leaf 0xf21a424829) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x10317b) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0xea15429845) (leaf 0x790da1ac35061092)) (.fork (leaf 0x16e2d4598a3) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(prev h 47 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(pinD h 61 0 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 54 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 4, 100] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x164ec2298)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xc21742681d) (leaf 0xc21742884d))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee39c718c7)) (.fork (leaf 0x18a2944a885) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21bc36851) (leaf 0x123816))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1822844c891) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x2bd)) (leaf 0x19a32462845)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11c888))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x54028)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13de744e6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b109) (leaf 0x17aeee2a4)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0x1c21842e859) (leaf 0x2023e4788e9))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x15a23445885) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1ea1f43a835) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x10e1a5) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x3a06c0d019231862088)) (.fork (leaf 0xfa1b43584d) (leaf 0xc6585308))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1b22e44c897) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1c23746c8a1)) (.fork (leaf 0xfe1ec3785f) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xba1340e80d)) (.fork (leaf 0x1ea2d459835) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(inc h 51 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(start h 6 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(filled h 19 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 3 0 5 (by decide)),(inc h 57 7 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 48 [46, 44, 112] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 76 [75, 92, 108] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x15eeb6294)) (leaf 0x1822e45b899)) (.fork (leaf 0xc21742d84d) (leaf 0xfa1ec1e83b))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x14624c42883) (leaf 0xf8dea3d2)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1de37c6788f)) (.fork (leaf 0x1de1fc3786b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1be2844f88f) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x158880)) (leaf 0x400608be1782c050040)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x114a27)) (.fork (leaf 0x16a2644a893) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1f21e43a869) (leaf 0x128820))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023f4788c1)) (.fork (leaf 0x1da2c4568ab) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x151872)) (leaf 0x1822fc5b83f)) (.fork (leaf 0xc217c2e851) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f63ac718ab)) (.fork (leaf 0x13623c4688b) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xfa1e43a835) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d232462889)) (.fork (leaf 0xde1ac3184b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x1422644b895) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xefdd8256))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x11221404805)) (.fork (leaf 0x1762dc59833) (leaf 0x14be9028a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(inc h 49 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 63 0 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 48 [47, 46, 40] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x14e86c)) (leaf 0x1f62ec5589b)) (.fork (leaf 0xc217c2d84f) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1f23a4728c9)) (.fork (leaf 0x12e23c44887) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x1e21c436869) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x2023f47d87d)) (.fork (leaf 0x1c629c528a3) (leaf 0x12964b494))))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x19a31442845)) (.fork (leaf 0xf21a432829) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13225c49887) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3b83806e8da1a83304e05c)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x6604c)) (.fork (leaf 0x1de2bc5588f) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x1816fb2a8)) (leaf 0x2023045f8b1)) (.fork (leaf 0x380400610bc1702c020) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fa3b46686d)) (.fork (leaf 0x19e2bc4780f) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf21dc33837) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xda17426845) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ba334658c5)) (.fork (leaf 0x10616d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1f23d45c879)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x20238468861)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x1322540c815)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 56 [54, 52, 120] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 110 [109, 112, 106, 102, 78, 46] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(inc h 59 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 124 [122, 92, 60] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x14a864)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xf616c2984b) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1d2394718c5)) (.fork (leaf 0x14621c42883) (leaf 0xf7de83ce)))) (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1a233c6388f)) (.fork (leaf 0xfe1c43782f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x10d19b) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x15787e)) (leaf 0x20230458841)) (.fork (leaf 0xda19431825) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x1a626c49883) (leaf 0x10c611420)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1f236464859)) (.fork (leaf 0x1f21e43b875) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x2023fc708c1)) (.fork (leaf 0x15a2ac4582b) (leaf 0x136e6627e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x172ede2a0)) (leaf 0x1822fc5d83f)) (.fork (leaf 0xfe17c2b84f) (leaf 0x202384608a1))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1f63bc758e3)) (.fork (leaf 0x13222442809) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea35469895)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fa3d47687d)) (.fork (leaf 0x15a29451885) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x19231c43847)) (.fork (leaf 0xf61b435863) (leaf 0x11e80c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23dc5b877)) (.fork (leaf 0x16e25c49817) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1fe37c6785f)) (.fork (leaf 0xfa1ec3685d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x2a04c02803)) (.fork (leaf 0x1762d459893) (leaf 0x14968b288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(pinD h 49 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(inc h 55 5 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a1140a805) (leaf 0x14d8ea)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xfa1742a84d) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3105208c11021441004) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x1e234466851)) (.fork (leaf 0xe21bc28831) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x18a15422805) (leaf 0x1181fb)) (.fork (leaf 0x1c230450821) (leaf 0x128649490))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1ca354668c5)) (.fork (leaf 0xf21a433829) (leaf 0xbbd70238))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x111195) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1fa3846e8d5)) (.fork (leaf 0xfe1f43d83b) (leaf 0x129822))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x60040)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x142854)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17def42a6)) (leaf 0x1822fc5c8a1)) (.fork (leaf 0x1c218428821) (leaf 0xb0559232))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15a2344280d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1e43b867) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x16e2bc53827) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1d636c668cb)) (.fork (leaf 0x1da1f43886d) (leaf 0xc8589310))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23dc5c879)) (.fork (leaf 0x1422644a819) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1c237450861)) (.fork (leaf 0xfe1dc3785f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb215424819) (leaf 0x19e23c2780f)) (.fork (leaf 0x1ea2d452835) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [10, 34, 66] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 2, 98] (by decide)),(bitC h 60 1 5 (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(filled h 31 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 58 6 (by decide))⟩,(up h 96 [95, 92, 80] (by decide))⟩,⟨(up h 48 [40, 16, 112] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 124 [123, 92, 60] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x161ebc296)) (leaf 0x1f23045c8b5)) (.fork (leaf 0xfa1742d81d) (leaf 0x19231c24847))) (.fork (.fork (leaf 0x1621c418829) (leaf 0x1d239c718a7)) (.fork (leaf 0x10d183) (leaf 0xfa5ed25c)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c2344678c9)) (.fork (leaf 0x10616f) (leaf 0xd259d244))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x2b5)) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xee1bc33863) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1e23bc68871)) (.fork (leaf 0x13225442815) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023c4708c1)) (.fork (leaf 0x1622b45288d) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x152874)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xc217c28821) (leaf 0x1f23a46c8c9))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15626c4788b) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be35c69897)) (.fork (leaf 0x1ea1e43a835) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1ca2d452885) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xd618c2582b) (leaf 0xc458123c))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x112a23)) (.fork (leaf 0x13225c4a819) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c237c688a1)) (.fork (leaf 0x1fa1f43683d) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xb21240c809)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(inc h 50 6 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(up h 24 [20, 56, 88] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(bitC h 0 1 0 (by decide)),(inc h 21 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(start h 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 120 [119, 104, 56] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 48 [47, 40, 16] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 62 [54, 30, 126] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x16ced229c)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xfe1842f857) (leaf 0x15a29446885))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x3d03c0748e61c832054068)) (.fork (leaf 0x18e23c43883) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1ae34c49853)) (.fork (leaf 0xe21a428831) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3ec768dd)) (.fork (leaf 0x1c62ac538a3) (leaf 0x12a64d498))))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21e438869) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1161f5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x12a824))) (.fork (.fork (leaf 0xb215429845) (leaf 0x7f07e)) (.fork (leaf 0x1e2304588ad) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x15587a)) (leaf 0x1822e4588a1)) (.fork (leaf 0x1c619431823) (leaf 0x11a884))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e23bc7586f)) (.fork (leaf 0x340580a012223044010) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b235464899)) (.fork (leaf 0x1ee1fc3b867) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1d62bc568ab) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba3346288d)) (.fork (leaf 0xe21bc3584f) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23a45c879)) (.fork (leaf 0x3605009912c25044018) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1ce39471863)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(inc h 53 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 43, 63] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(low h 116 [115, 114, 120, 100, 84, 52] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 126 [125, 118, 110] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 96 [92, 88, 80] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 59 [63, 51, 123] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 124 [116, 92, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x15aeae55a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xf617c2d853) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1da3a4728e3)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xf75e73cc)))) (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1de1c437867) (leaf 0xce595242))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x188f0a2ac)) (leaf 0x202304588a1)) (.fork (leaf 0xea1b432863) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1a625c49883) (leaf 0x10be10266)))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x1c23644c859)) (.fork (leaf 0x108177) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x1762b45582b) (leaf 0x13f8ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1706d95b0)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1c236450899))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1de3b4758e3)) (.fork (leaf 0x13224444885) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ba35469895)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x2023f46e87d)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ce32463887)) (.fork (leaf 0x1d21a424829) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ae2644b817) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x16e2d459833) (leaf 0x148689288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(prev h 48 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(inc h 61 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(prev h 54 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 52 [36, 20, 116] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x165ec4298)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xfa1842e81d) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ce38c638a7)) (.fork (leaf 0x3105209411821441004) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1a233464851)) (.fork (leaf 0xe21bc34851) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x110a1f)) (.fork (leaf 0x1822844c821) (leaf 0x127e48276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x63e)) (leaf 0x1ca32462885)) (.fork (leaf 0xe21a433849) (leaf 0xbb56f238))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x10e195) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1f43d86b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xe214424811) (leaf 0x5b036)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x13ee764ea)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x1538f6)) (leaf 0x118a2f)) (.fork (leaf 0x1c21842c851) (leaf 0x119802))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15a24446885) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1f23846c8d7)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x16e29c51887) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21b43284d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23dc748b9)) (.fork (leaf 0x1722844c895) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1c2374688a1)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1ea2d452895) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(inc h 51 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 46 [48, 62, 14] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 34 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(finish h)⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(pinD h 58 1 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 48 [44, 40, 112] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 124 [123, 116, 92] (by decide))⟩,⟨(up h 76 [74, 80, 92] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x14b8e6)) (leaf 0x1f22e45b899)) (.fork (leaf 0xc21742d81d) (leaf 0xa213424845))) (.fork (.fork (leaf 0x16210418829) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x14621441803) (leaf 0xf95eb3d4)))) (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1a233c668c9)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x17e27c4b88f) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x18ff182b0)) (leaf 0x400608be1782e058040)) (.fork (leaf 0xee1a433863) (leaf 0xb85692d0))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1e23bc748d1)) (.fork (leaf 0x16a2644a885) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1f21e434859) (leaf 0xe55c3250))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x2023e4788e1)) (.fork (leaf 0x1da2b4558a5) (leaf 0x139e6c280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x176ee62a2)) (leaf 0x1fe3045f89f)) (.fork (leaf 0xc217c2c821) (leaf 0x2023fc608bf))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15623c45883) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1be35c698c7)) (.fork (leaf 0xf21d432835) (leaf 0x12581a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1ca2b452885) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xf61ac3184b) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1722644b895) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x1fa1f43a83d) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x9a11406805)) (.fork (leaf 0x1762cc51893) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 88] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 63 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(inc h 56 6 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 76 [75, 74, 92] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 89 [93, 81, 73] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x16bed029c)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xc217c2d81f) (leaf 0x13225444885))) (.fork (.fork (leaf 0x101133) (leaf 0x1f23c4748c9)) (.fork (leaf 0x12e23c43883) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ae35469853)) (.fork (leaf 0x1e21c436851) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x107145) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1c62cc528a3) (leaf 0x129e4c496))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x10e1c5)) (.fork (leaf 0xf21c434849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x13225c49817) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1181dd)) (.fork (leaf 0xfe1ec3583b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xf3)) (.fork (leaf 0x1822c4578ad) (leaf 0x143856)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x181efc2a8)) (leaf 0x2023045f8a1)) (.fork (leaf 0x2003085e0b816028020) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1da3345686d)) (.fork (leaf 0x14224447889) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c23646a899)) (.fork (leaf 0x1ee1e43b837) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x10d1a7) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba3446688d)) (.fork (leaf 0x10a16d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x10413f) (leaf 0x1f23a46c8b9)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x20238450861)) (.fork (leaf 0x1fe1fc3785f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x13225c0c817)) (.fork (leaf 0x1ee2dc59897) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(inc h 53 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩⟩,⟨⟨(bitC h 24 0 0 (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 59 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 124 [116, 108, 92] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x15deb4294)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xf616c2981b) (leaf 0xfe1dc1f837))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x14622c42883) (leaf 0xf85e93d0)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1de33c6588f)) (.fork (leaf 0x1de1c43784f) (leaf 0x122894))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x11519b) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0x18c7112ae)) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xea19431825) (leaf 0x11b886))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3dc3c0778ea1cc3385706e)) (.fork (leaf 0x1a62cc49883) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1f23644c859)) (.fork (leaf 0x1f21e43b859) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x2023f47c8e1)) (.fork (leaf 0x1622b4558a5) (leaf 0x137e6827e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x173ee02a0)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x10aa13) (leaf 0x1822fc5c8b7))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1de3ac718ab)) (.fork (leaf 0x19226448889) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be3646b8d3)) (.fork (leaf 0xfa1e43a865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x16a29451885) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d2364648c5)) (.fork (leaf 0xda1ac3182b) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16e25c43817) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1151df)) (.fork (leaf 0x1fa1f43d83d) (leaf 0x12b826))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x5209404805)) (.fork (leaf 0x1762dc598a3) (leaf 0x14585a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(inc h 49 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(inc h 62 7 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 119 [120, 117, 115, 103, 87, 55] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(inc h 55 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 100 [98, 108, 116] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x168eca29a)) (leaf 0x1f62ec598ab)) (.fork (leaf 0xfa1742a81d) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23c4748e5)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1c234464851)) (.fork (leaf 0x1e21c437831) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1101a1) (leaf 0x128e4a492))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1ca33462885)) (.fork (leaf 0xf21c434865) (leaf 0xbc571238))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x117195) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe8dca252))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xc3)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14167b284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x154878)) (leaf 0x1822fc5c841)) (.fork (leaf 0x380400610bc16028020) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1da394668ad)) (.fork (leaf 0x11318d) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1e43b837) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x16e29c43827) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1b43284d) (leaf 0x120890))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23d474879)) (.fork (leaf 0x14226444819) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c236468861)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x1a624c29813)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 52 6 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1a02402803) (leaf 0x14c868)) (leaf 0x1f23045c899)) (.fork (leaf 0xc21742a81d) (leaf 0xe21a428849))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1de39c718c7)) (.fork (leaf 0x14a25442883) (leaf 0xfadee3da)))) (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e2384688cf)) (.fork (leaf 0x10c16f) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1822844f899) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x2b9)) (leaf 0x1ca334648c5)) (.fork (leaf 0xde19c31827) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1e23a4688b1)) (.fork (leaf 0x1aa2d44a885) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1f636c698cb)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x4c018)) (.fork (leaf 0x1da2c45688d) (leaf 0x13be70280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x179eec2a4)) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0x1c21842f821) (leaf 0x1fa3b46e8cd))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x1962ac4788b) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ae34c63897)) (.fork (leaf 0xfa1d432835) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x1961ac2d84b) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x360680c918c31044048)) (.fork (leaf 0xfa1c43686b) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x1b22844c897) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c237c50861)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0xb215c24819) (leaf 0xd212414809)) (.fork (leaf 0x1ea2d459895) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 6] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 66 [65, 74, 82] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(start h 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 57 5 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 48 [47, 16, 112] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 101] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x14f8ee)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xfe1842f84f) (leaf 0x1b23244c889))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x10e1e9)) (.fork (leaf 0x18e25c47887) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1e21c428831) (leaf 0x124898))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1c629c51883) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x19e32463847)) (.fork (leaf 0x1d21c434849) (leaf 0xbed7623a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1ae2644b887) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xec5d1254))) (.fork (.fork (leaf 0xb215429815) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1e22c456831) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x184f022aa)) (leaf 0x1822e458841)) (.fork (leaf 0x1c619c31823) (leaf 0xb4561234))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1a626c4a893) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x15a2ac5188b) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1de1c43786b) (leaf 0x121892))) (.fork (.fork (leaf 0x1821041f83d) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ca38c51863)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x12d82a))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xc21741081d)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x1576a754c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(pinD h 54 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [48, 39, 63] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 60 6 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x352c09bcd33026f04e409bccd3026f339409bccf5026f341409bcd15026f343409bc137174104e66ab81399b2604e6665813982722e82006c143001b00346c841439b06050e0a18d84801b00340becd711b01025604a8d4e802705c4009c0131a3905c60b8817d8306341a0b8c17102fb05ec67b417182de05c60be8ce6801b04f4006416f827a05be0b88cd4827b04f40b7c13b198104f60b7813d826a04f60b6813d995604f6656813d994204f6651813d992604f663f813d98f204f65e98c7a801b003409ec171027b05f409ec013027b060c09ec17b027b35bc09ec095027b353c09ecd6d027b355c09eccd5027b339c09eccf7027b341c09ecd1d027b34dc09ecd17027b346409ecd0d027b341409eccf5027b339409eccd3027b332c09ec13d17410256009809582de025609d809582e202560be809582f602560c180958042025604a818781ee061e68d81879956061e69a81879982061e6a8818799aa061e698818799ce061e68b818799ee341a009c013030f060c68440138026061e0bd8cf8802705f4009c01319d105f60b8817d830e33620b8c17102fb04ec661417182de05c60be8cb082df04d40b7c171192904d66468135826a323a07bcd3f01ef03dc69e400d801a05be0c1816f82f605be009816f830e05be09d816f82fa05be6a9816f9aaa05be69e816f9a7e05be010816f9a6a05be04a816f9a3605be684816f99f205be674816f99b205be661816f995e03de65080f797ba328a04acd3f012b34f404acd0d012b2fcc68740219a7e008669e80219a4600865fb8d24801b0084006c187001b004c006c183001b05ec006c13b001b05c4006cd39001b34ec006cd23001b3494006c095001b330c006ccd9001b33a4006ccf9001b3424006cd1b001b3474006cd0d001b343c006cd07001b33dc006cce7001b3354006ccc1001b003407bcc9501ef32ac07bcca101ef328c07bc0f702df1b545cf400d991a00360068c8e812b05f404ac171012b32bc04accb1012b328c04acc95012b0254647402182de00860c1802182f600860098021830e008609d802182fa00860b8802182da008668f80219a42008668680219a12008667c802199d2008666b802199b200866658021998600866578021996200866508021992e0086010818998f231fa0c3c13b030f061c662413b997204ee09d8cba82df060c0b7c16f1a15060e67e8183800633fa0b7c17b02df05bc67d417b99da05ee09f8cee82df004c0b7c16f19d5004e0c58013830e004e66d801399ba004e6658013998a004e65c8013802632ea0b7c16f02f7062c66f416f82f605be0b78cc882f7060c0bdc17b196d060e0c481838306327a0c4c18d03130624645418da14a06368518c76831705bc0c5c187198d05be0bd816f82de32d20bdc18302f705ec64e41838312060e0c18c888313428c0c4d0a118e9061e0b7818782fa32ca0b7c17b02df05bc64d417b830605ee0bd8c86830742840c1d09f18e505f60b7817d82e232620b7c17b02df05bc642417ba13e05ee84e8c7082e305bc0b8c16d190505be84e816fa13631ba0b6d09b02db4264636416782ce41620b5c16720ad05a682a8167976a414a005c00b1e0d05960058f0482c7002c781416180163c020afc00b1dfd057677e800b975a3bea004c009001730cc005415b8012056e618800a800f0024003cc2f0015001600280079856001a0acc00502b330a40034157800a055e6138006828f00240a3cc030015000e002800397de001a000c00100072fac0014145800205165f48002828700040a1cbe7000504fe000813f97ca000a09dc00102772f840014135800204d65ec800282672edc099cbaf178d04be5da812f975a2f12096cbaf025b2edc5e1412b975a04ae5da8bc0824f29540054123949e002a08fca4b0015046e524800a8233288c0054117943e002a089ca1d00150426508800a820f002c083ca0300110416005810594020022081c00b020727f400440fd801603f64fd800881e7265c00340f1932a001a077c993000d03b64c8800681d7256400340e99296001a073c947000d037e49f800681b7242c00140d38e8a002a068c7430015033e3a0800a81971cdc00540bd8e6a002a05dc71b000502de38a800281671c4c00140ad8e22000a055c68f000d02a63468006814f1a2c00340a58d06001a051c681000d028633f8006813f19dc001409d8cea000a04cc65b0005025e31a8002812b18cc001409389ae0022048c4d30011023e2688008811b1324004408b893e0022043c49500110216247800880f31234004407589120022039c487001101c6242800880df120c004406d801201b6240800a80d70024035c47b001501a6004806988f2002a033c40f00090196206800480c710240024061880e001202fc405000901662008004809f0ffc002404d87ae0012025c3d10009011e1e58004808b0f240024043878e0012020c3c3000900fe1de8004807b0ee4002403b800a00ee1db80068073001401cc3b3000d00de00280378762001a01ac005006b0ebc003403387160002018c383000100be101800080570804000402983fe0002013c18f001100960c580088047059c000401f82c2000200ec0ab0009006e05380048033028c002401780e2000200ac06d0001004e03480008023019c000400f80ca0002006c0430001) (ReplayFast.packedGroup 6 0xcb6791832d9e4a0cb6465832d917e2efa195c4b105b90ca602881e0863b036418ec0dd17790c6e5d9831b91420c6e3348904861f4234847420da0ca08361069066861b00740954301973e0c0605f830086170cf45de40878a8a021e0438540860b12fc182cbb9060b28e45d84303882e0c0e20f812a8603016c15e42ff8c4a2e7217ec2c105ed0be609d813685ef2dd45dd42f59e120bd64598f0a85e722845ce42f196e22eea175c14905d703245ce42e997420ba605c82e9824a053a047c545011f1504047c08f05d3021c09742e797660b9e1bd82e797ae0e02172c84917510b8e21a82e3887604aa170c0b504c50b7e49182df94562a8216ec1c305bb06d409742db97660b6e29282db84ee0b6e03c837685ab212c5d442d385be0b4e17882d397560b4e4298ba683832eac0e0c17f03830b141834195972606565328b4e831b2ec40c6cb9d031b22a40c6c041031b06540c6c18d03830cdc0e0c51d0ad100465d9801186ee00460088380829b06ec0a6c1c11779052e5d0814b829605365f8814c85a32e74168c62f05a330e431342cf97420b3e03e814a859b0ddc5d942c990362ee2161c37917650b061068bb882a7054c5d0403d807a0afa147c28f174d0afe5d982bf86460dda0a4c149174103f608380fd81fa0afe28682bf856a2eea15ec10b173d0aee16b82bb85b20aee5dd82bb97520aee5888b7485732eec15ccb110573212415ccb8116e90ade53e82b794f204ca146c28d174d0ad654282b5951204ca159ca710f410ac63db82b18f722efa157c39b0a810ab65d382ad85e20a2a155c20d05572b04155c8590515078e0f18ba285532e94154ca6705531eec3d04071974601c60f1807180e20aa6254812e854f262c153c3fd17610a2e1458ba685370a6c7de42a585363eea14cc29920310a8e14c901a85430a6c7df429f85363f0214ec29920390a6e7db829b82b23ee214cd0150533056c80b41e583ca2e8a14bcba5052f139414bc4eb052f04bc14bc7a3052f056c117c785045d07960c781e5980a0792121c2431fa90a561218fd28527090c7eb429184863f62144cfe70513110c7f44285a07a0a16286903e85071504141c545050701bc13b4281954e0a06554825c84f7001c24942778a0209de27c812e84e320ec5d4426f85262e9a134cba504d31e84134c7a904d3046c117425f9776097e2fe825f8472097e280812e84b728e412cc1e51745095e3de818e84a7152c129cc050a8909461f5825187be04aa126c3e7049b0f740954249977609260218249808a18020c9cba903272e9c0c9c7d30325091e4d28247935604b2121cfcf048700147e8423f85ae0c4211ecbab047b061418342398bfa08e60478600846b26b4119ca71169d08c65b98bba845f1df4099422d931208b64c7822d9762022e1d2846c804b2e8c012c1e1004b078c012c0250117022c097422b92f208ae4b5812c845311bc114c46d0453012c114c04f0255089e10a8ba2843f29cc10fc4ed176506060c08ba0842f152410bcc250a8508464dd812c841f02fc5d0420d95960836561820d974e08362bf8bba841702fc12e4209973e08260288209818a042a103c42308e108164c28205930608164bf82058216081602d8bb08407180c5dd42018c022eea0ffd097214d00060008f9083fb00047c741fb80023e320fcc0011f1507de0008f88812b025471f41f5812a38f20f9c0951c7507c604a8e3883df025471b41e7812a38d2006c00d1b9903d607a8db683a303d46da41cf81ea36ca0e6c0f51b61072e07a8dae8287050c6c741c9828636320e3c1431b1506fe0a18d88837b050c6c34013802635fa0b7c16f1acd04f609e8d2e837304f469640cd819a344a0dbc0cd1a21060e0c18d028367060c680417b82f633ca0d8c17b19e104e609c8ce2826f04dc66841a9826e333a09dc13b197d068609d8cbc826b04d4649419f826a32420b6c16d1901066e0b68c7e833342646354197975a0cca0cacbad0661064e5da823483230a445d3418f83d62e8a0c6cbb5031b2ee40c6caa90acd062e5d5818b858a0c320c4c46d0313010c2384187954e061e554826282e32c445a9414589fe0516283812e80033e14000c0011f0d02567188095828a38ca009c16f002735ac009c0130129039607180e581ca05c65d38171825605c6368817182ae04b20b7c13d02df05c40b7401382e2004e0098d36827b033409ec13d1a2905c609e817182e23462066cd0d019b343c061cba101870334061c0c3030f2e740c3c69b173d05be699816f9a9605be6a6816f804234b209ec13d02df060c682413d827a05be0bd8cf4827b04e409ec16f19c904e609b8139827a334a09bcccb026f333403fcba100ff01fc09bcb9d026f19ac5d2400d81ea00360068db881eb36ac07ac1471b59003600680f5802603d60b880f59b4e03d66c980f59b2a03d60be80f5826e03d66a780f59a6a03d669b80f59a4603d669280f59a2e03d668680f59a1e03d607a81398da62e7a09bc143026f003409bc13d026f05bc09bc17b026f05c409bc183026f369c09bc17d026f36a409bcd8f026f35c409bcd7f026f35a409bc139026f334c09bcce5026f04dc0c3ccf5030f341468c417d9b2a05f66c9817d9a7a05f65fc8d3e826f04f409bc16f026f05ec09bc183026f364c09bcd69026f35ac09bcd57026f)) (q (ReplayFast.packedGroup 6 0x4e40c1429f8272366a0e4cd7d0391071e6bd81c6853b35e40e341bf853a06fa0bdcd75037d04e60bd8138853b35dc0bdc17b1ab504f60bd8d5e804304f401041b9837200820bdcd4102f705ec6934135826a0be20ffd09303fd06666338198841b31a40cc416782ce0de20b5c16b077d05a60b4820c82cf059c1c1416b82d60f020b4c169067d0a6e14d838a85330a641e14295852a0d1214dc29b07190a6614c83c6852b0a541a3429b853e0a7214cc29b05450a5614a8298853f40241c7429ba00e0f2214ad00506910a46148839285270a4c1cc424384860d2a0fac1f507950a4614f829085270a8414942438536090a0fac1f505290a7e14f8fcc85430a847e5429b85363f220fac1f51f8d0a7e1ac829e85430d4c150429b869e0a6a0fac1f505490d667d4839e86a73e9c1d1434f9f4a0d3a0facfa307990576773815c83e70ebc1c341f187620e9a0f7c3b30759079e1ea83d083970f5c1a941bd879e06f675883d2836f3a1c1ec4095812a0e220d9c1f5077506c60f983bc835307c41f041a183de0f8a0cfc359033f386c0f341839b2e072a09ccd730379033609c80cc82f705ec0db41398272060a0bdc19f036504e609c817a833f06c40cfcce1033f06a40cfcca5034106660cf8199833231f21b1c3f306c70d8c5d8436ba1220dae84981fe852f137c14b42db8a560b6a0c7c75706d501c6038818e8893030c351444381861a92040c07f0101050e0a18ba080b301645d0418d80f2063211cc239177502be00180ae886717f45dd442f8f4e2e92214c7a3174910963d28ba48843224c5d5441b90722ea21bec37d176507a60f48ba283c307845d1441596122ee2072c83d1751035e06b80e48823236c5d8440f8bfe2eea206c6051775102e4828bb2881323845d8413f800e284a088c111173d026e09f809a86130c245d54307860e2eaa203c7a917490f163158b9c821b04345cf410f821e2e7a08ac115173d053e0a78ba082a305445d0437b86f62eca0abc15707890e061c08bb286ff0dfc5d9402d805a2e72202c13f0cf5100e46c8bb0880323745d843ff91ae2ec21fec22507fb1f4c5d3414b9742052e218814a87f70e742a0405d80ba0fee3258b9e87f323fc5d943f7925a2a821fac0d507eb038409543ef82ae25321f6c2d707db2ea41f6cb1117750fa60ad83e989520fa62bc84a287cb0e742364135826a329a1acc3591c890f8e1ac8e4687c30d6472443df9d3a3a8a1edce9d1d490f6674e8ea087af3b1c76543d59d8e3b321e9cec71d910d4e1a98eda87a30d4c76e43cf86a63b621a7c34f1f610f361a78fae86970d2c7f043cb86963f7a1a4c349201d0f261a49010868f0d1c81143c7868e40921a2c34520590f0e1a2902e867f0cfc82f43c1867e4182106c20d20d10efe106906a86870d0c83f43bd86b2392a1ddc3591c990ee674e8ea6876f3a7475443b59d3a3aaa1d9cec71d9d0ec67638ed0875f3b1c76943ad86a63b7a1d3c3531dc10e8e1a78fb2873f0d3c7da439986963f8a1c9c34b1fc90e3e1a49012871b0d1c813438b868a40c21c4c3591c9d0e1e1a98ee2870b0d0c8404013802637221c1c33f20c50de6106906c801b00346f143778f760dde3de854086eb1e341bac78102650dce5358ba486e306741b8c1a5025d01361ce8476808b2e7c022c04d008b0114088436f9772205a1b6c51306db1454097436b914e0dae5308a1286d3016c1b4c05d11ad07ae5d181eb973e07ae08a81eb84e607aa1b2c05117390d8e4c6836387ee2e7a1aec81b060d0bae5d082eb80fe0bae33482ea804b2e8c012c1e1004b06940124355830a11b2045c17f0115048e0918132814b0294138434d82ea042e05f810a85d30b64174c861174d066e4d6819b96fe2d4a0becbb302fb10640bec2e702db0d340b6c3551779016602c816d80ce05420a1c04f0287018c0a8413b8f422e9209bcba5026f1df43d340f7974203de17480f7829e03d6098812a804300846a3400d801a004e07a801381ee004e09e8013819a004e0c1801382f6004e09c8013826e004e09d8013826a004e65380139946004e5d180138026050e5ce814380aa3282009c0f7002704f4009c0cd0027060c009c17b002704e4009c137002704ec009c1350027329c009cca30027004c0a1cb9f0287192c650401381ee004e09e8013819a004e0c1801382f6004e09c8013826e004e09d8013826a004e65380139942004e00981439b46050e6c981438372050e07d8d2281ef03dc0a1c16f0287004c0a1cda3028705f46a340f7802603de6d280f7839203de6b88d7c804303dc010c021028706e46a440f781ee050e09a8143994e050e09d8143826e050e09c814382f6050e0c18143819a050e0108d28826b04d40a1c16d028706640a1cc690287319c0a1c19b028731e40a1cbcd18f5004e0a180139ae2004a1accba306b339041acc21b1c850d4e5d4835386a60d665dd83599dae0d6642f8ed486a73b5c1a9c2d31da90d3e7d5834f82ae3eb21a5cba106973f741a5c4291fb50d268058349800e40321a3d021068f0c1480f4345a0520d16004902a868741ec1a1d07d06832c6c5d4433f97720cfe82d833f95524172106c20d17710cf65dd833d85ee0b9219bc427066f10a45a94335825e0cd613b83358952150a199c81f03810cc613b8202865f3c24197c8a31e15) (q (ReplayFast.packedGroup 6 0xcf6570833d867a128e0a284a3873a094a250c81509430a04250cba709430fb45aa449f88622eca174c2d305d112761628306893709f40f144998442098224bc3bb092f40fc24bc2b5207912567ca849587563e4a15ac2b50289124e792849398363c8a248cf0909230c9c78543d783ce0f5e70483d786960f5e1eb8e7281c7348c071c0e31a4908367ac820d98423d5a0ccc20d033318540cc448f834609721f9cbb307e719a41f9448d9e1212364548f0a827f229c09f411385e2044e0898230891701fc245c47d029112261f68b56890f3cb47a340d78d96035a242c20d090b185c0cc448387b6152a0a9c15309072f8c0a7448188321206216812a85b30fb416cc2d904490d6e7ac835b86b63d5a23fc3f502210fce5d983f392420fca23ec9b108fb2e8423dc42317650b8611182e088f31c0c108447786e604ca235c1590259063e003818e88cb2eac232cb9f08cb2e8c232c215047911866288414855f12f4157432983460ca21f7c8a507dd117e5cf845f80b6117e12882bc81370e8404dc0570135117603b845d80f62ef222dcb1116ad115e03f813a88a30844118444f94b6113e5358132889b2af420a444b9752112e55f844b957a112e123844b845e112e381841a85d30ba45dd43579eb20d5e1ab8f5686272ecc189c16d06270c4c225cc170585102e7f3840b9fd2102e21c840b887a04aa1a3c05b068f0d1c0f043f391420fe21f1cb9f07c70fc418042bb957a0aea1f0c18d07010c4e5d9831386f60c4e1668313862605b21efc2c307bf0b341efc01707bf00c45de4225844a09c20b6c0dd02db03640b6c16d07e90f6e28183db89f604ba1eccb9f07b304441eccbdb02290f5e0d48e5a86333c2418cc3191e150f5658b83d594b22d5a1e9c7bd17490f464248ba8862b0c5413d43cf842a0c421e6c31302ad0f2e5dd83cb85a610ca1bac2d317750cae700832b86ea37fa12bc7bd04af095c195c32b03c10cee650833b80aa328a0e2cdd1038b07146e7430b86760c2a108c9bd04210ad60a382b481df0e941e540cb885e032e09b80ee817b032c05ec0bd01c90f2e1d583cb873a0f2e5d983cb97620f2e32483c991420ffa1ccca2d07310f1e1108266873328cc09940b9974202e605c8399829e0e6600e826281a303440994393922e2efa1c7cfe7071f037c7f442b38cd20aca1a4ca7116b50aa633482a881bf272406f4347896a0d1e256812e81df1e1409940df938604b202ec3f900bb102c02ec0df00bb03bc096405580aa017602e8b9c868b2e8c1a2c05b068b12f40f042a5930a2ee20fbc1f71f2d0a8e7a18f6085433d0c7ad429f9e1e3ca20decf0f1e5d05760de815c836f39bc0db419f833e395a116cdeb1c0907366f58e0a839737046ea41839b82376a09ac135030505ee0bd818283430e640d0c39302730e3c09cc13902bf057c0d0c1cb03430d240d0c34703430d140d0c1a1039b0a940e6c2a3039b0a840e6c29f039b04d40e6418f9462063a0dfc983045904d609e81be819b04d406641b9826a06e2010c13500410f0609a83c0873304d41cc4393826a0e4a1c7c135071d04e609a813882bf04d40af41cb826a072a1a4c13506910d1e09a8346868b04d41a241a1826a0682152c13505490a8e09a82a2854304d4150429f826a0a7a0e6c135039906fe09a81be827b04d409e43c390ce26da19ccadb0d550bee17d8338846f2c94385416f8b8208da010c02102dd0f060108d60837306e41e040cd819a35721e0c0cd1ac504f6066813c870b0e1484343b5876a421a0b3d04702cd0ec682383b0877741141d8429b853640ea1d7c3af20750a4614883ba80033db400043ad9eda0eb21dfcf6b07590ef679d8f52870f3cec7aa400b80163c7a0f9c38703e50e361c3838c87070e0c1c641c99cce39fa04ace17012900360068dfa82df05bc0e440cd819a350a1dbd08b211d066663c8198841b31e41064299853240e214ac295206d0a4e14983b687770a4c7fa43b985263fba121c2431fd90ede1218ff083eb07d47f540cd819a34a2010c0cd00410e1683c8384876b41dc1c24343a0ea0d0a1d9d0730685059e82881668763413c0b3416ba09a05aa0b4d04b02d10a6e801829a875f400414d42919f420a42000cf8300010eb67c0800083fb3dfc0fe43a79efa07f20fdcf7b03f50e8e7bc81fa83f33ddc0fc439f9eea07e20fbcf7303ed0e661cc8f5c87270e4c7a2439987263d021c7c38f1e550e4e1c78f26827304e4788438f82723c32005cef700150596779816482c73bbc0b141619dda05820afc38f02bd0576774815e827304e40ae438f82723baa0f9cec503e50e3676181f283e33b040f8438b9d7e07c20f7cebd03dd0e2675d81ee83cf3adc0f341cb8712072a0deceb3039504e609c81bc871304e475a43879d360ed21c1ce9907690de674b83b686b33a541db43539d260ee21a7ce9107710d2e74683da86930d241ef41b79d120f7a09cc139036d0d267458139827239b21a3ce71027304e472a43458272396204ace2d012906ce71581b2867f38a40d941b19c4e06c217cce25036106a671081a883430be40d0419f9c3a068209cc139033d0be670f81398272380a152ce07027304e46f442a39bda04e609c8dd28543375c09cc1391b7d0a7e09c8dc283a336840e841cf9b3a073a0e6c29f0399060e6cc81cc8273) (ReplayFast.packedGroup 6 0x1f401ec051007b00f4277c2e709df0544277c11509df0194277c04709a113b655484ed954e0992275c06b09d712c415b44dd89f21372271c1a509c70674271c27709c70cd426ec4e104a5136e79e84db89260a7a052cf65014b07f4052c1fb014913665dd84d9888213661778200892b2ea424ac827085d0ebe27083af89ce0ebe1b883af825e0ebe1108264822701fc09d40a58876029624a80a59f360eba050c0a1014903ce08980f3846203ce11780f3957e03ca07ac12501e9135e1e984d7855e2e8a012c4f9004913560fe84d5875e13567cd81fb874607ee0fd84d5841a3d7a269c1a309a7069c269c2b3173910f6111826087bf269c1ef426584ca10f65fa8260862f10f418bc439062f037c18bc00302550ac630682b18c120ac2079c41b01e702a407940c99752032658880e480a71e4c072402d973a00b60d1802d80fa00b6029802d862e00b6064802c89a3006409544cf874a133e1f8846c87ff045c1ffc11905ed06165648185957e06165d38185977606160c2823e812f0ffc04bc097081112d65cf84b587ea12d6128810c840b081425ac983173d0efe5888ba8857f2e0422d429b80fe0a6e03e829b82760a6e3ab8b9c817b299405e425f81ba097e070825f81aa097e06c825f9766097e240825f82fa097e03e825f857e0fd2030c25f00c30184198429197420a460ba84b483570efc0d5cf6703570e9c0d5cf9d03573d8c0d5c3a303573e6c0d5c29103573d7c0d5c39f03573e640d5c1ab05370a6c267cfff099f0a2412144c19ff60ff614c9042839f073c26043258a960c961fe8380835b0c940d6434d869a2e7a193c3271739133670084cd8f0e37fa1d7cf9d075f0a441d7c3b9075d132e2658f248993104c264c41d0993093418c44c394e2130e5d984c394ca130e53a84c39746130e26184c99772132621a84c9971e13265bd84c99722132612984c9977613262648ba08997232479144c9842a13260bf84c9840e13262fa8308898b2e9c262c4f9098910d65328435898e2e82174c2e9086b21bc1844413882610d621a8470883b04ac20ec24d083b107423644c782fe02f2253c1a3094d131613b84c585ba13161108190898729c4261c39d176512460ba80bc84d31244134c26917390ebe7fe83ae88df2eec237cb1108a1118606e846181b211861fa846188ba0162226ca2d089902ee2308bb8816f02dc05dc0bb0449048e089812382460bc221dd04908770a141dd43c19e4a0f064628f22863310ec23742b78a860ade2a082b789ce09da153c21f0a810a4e172829397760a4e13b83ca83eb29940facb8d03eb0adc0facaa308b5074621a847283570c6414941a1863207d20afc2a702bf06ac0d04139835604e61538138812b06ac04ac2a702bd00360068094819b0a9c06641b9854e06e209ec2a70279060e0d58182826b0a9c09a40218042074215dc2a707810a4618c829085370aec14d41cb8356072a1d7c2bb075d0a6615d8298852b0aec14a43b986320ee2121c319048513060d58dc4897f06ac6e3401380263782079c0f3025912ee5548bb8897301545d144b784f2044225ac2c5096b02fc0a744b3924612ce4938540895f1e0c257c779177d127e03f849f8cd2127e24f8148891b0fcc5ce43fd80f209da150c5a7025d07e61cf81f983f20a8610682a087bf2c645a9433b87fa2ea2006c013001b379c0064021854e00866b88020841b3dbc106c20d1ee10c667e1831986c63f1215dd0350577087c8194013802606ae15d81ab973a06ae5d181ab9b7a06ae0d58dba85772e9415dcdbd05771d646dd42a786762e8a134c31904d312345d8422780fe052205ecba5017b29c405ecbb3017b02f4113c305044f087c113cba3044f0854113c39d0a8102f616280bd817a089e5dc8227844e0fea05ec0bd04d308545d140bd858a02f615d80bd974a02f65cf80bd817e02f653880bd976602f624580bd967602f65a480bd94d602f65dc80bd860e02f618880bd85d202f65d180bd854e02f620a80bd902a02f643f80bd974e02f611f80bd977602f65d480bd957a02f622780bd817a09a20acc13102b31c0c0acc12b02b30564123404181ba010606c804187ea010602083de895b005c5de42bb857612b610a8ba289571204166431f9e120c7e18f8f0a835b06b413d448384ee2eea007c149001f003c0a74395872a120a198c33117750c560d28315896a0c52253c0c904b912965cf84a586260f62051c3c50147028c17f42bb8576129616284a597720fea251c36307c9127621381be87cb108c1f243fb903e0c1a1aacd5906ab1c0c6ab40ab845e02a620d80a981520392053c0a7015702ac138433d97520cf611780e4854f0a9c19ec205067b108c19ec39d06a90aee5dc82bb974a0aee53282bb858a0aee5cf82bb817e0aee5d182bb893a0aee40a82bb974e0aee5d282bb867a0aee43f82ba878f06741e342bb86220aee11f82bb94e20aee5d982bb88620aee53582bb89d60aee5d482bb97760aee1fd82bb873a0aee2a282bb82920aee03f82bb80fa0aee5ce82bb89420aee25882bb856a0aea250ca6b094309a4250c74b089d0cf65dc833d973e0cf6162833d86220cf65d2833d94e20cf65d9833d94ca0cf653a833d893a0cf65d1833d817e0cf640a833d89420cf65d3833d833a0cf60d2833d847e0cf61f6833d96aa)))) (q (q (ReplayFast.packedGroup 6 0x9161608245902a0916164824597460916122824f9742093e05f824f822a093e07b824f83aa093e5d4824f84ce093e135824f844a093e1a0824f96220802122c2c1048b0404122c2d5051d0406234810188b20406231810185ca04061228101844604062798101849a0406033814e807b061401ecbab007b0fec01ecb9f007b0fc401ecbb1007b2ee401ecaa9007b0d8c01ec469007b205401ec03d02030454080c25502030914080c25b0203093c146403d977200f60c2803d975600f65d1803d859200f640a803d805200f61fd803d973e00f61f8803d976200f61ee803d955200f601f803d86c600f6234803d88b200f6231803d88ce00f6080803d878e00f601e82ab8ba60aae2e482ab8abe0aae15582ad855a0b4e20a82d385820b4e1df82d397760b4e13b840c855b2e8c156c3c7055b0c14156cae7055b28dc156c54b055b09dc156c145055b0ae45d442ab878e0aae5d582ab97720aae15582ad882a0ab618282ad946e0ab62a582ad84ee0ab60a282ad97760ab617282f685572eac155c2c105570a34155c2ab055b03dc11242ab85820aae15584f2807b0fec01ecb9f007b2ee401ec185007b2eac01ecba3007b014401ecb9d007b040401ec815007b00a401ec3f1007b2ec401ecaa9007b0d8c01ec469007b00f4156cb57055b2d54156c9eb055b1084156c48b055b2ea4156cba5055b2124156c4a1055b2eec156ca2d055b0ab4127c2c1082900f61fd803d973e00f61f8803d977200f60c2803d975600f65d1803d859200f6014803d820200f61e3803d902a00f65d8803d955200f61b1803d88d200f622c803d88c600f6233803d868200f601e824f849e0b4e20a82d385820b4e14682d384820b4e1df82d383d20b4e5dd82d3881a0b4e0378276849f2e8c127c305049f0a44127c4f103d100f61a0803d975600f65d1803d820200f602b803d809200f6164803d83ba00f6133803d844600f65d4803d849a00f6588802b977600ae234802b88b200ae231802b974200ae0a7802b801e00ae08e802b805600f6207803d805e00f62848bbc80572eec015c02b007b303c01ecbbd007b14242064029830a00a65d5802987f600a65dc8029955200a623480298bae00a640a8029974e00a611d8029849e00a65d18029807a00a6169802996aa00a601482d7822a0b5e0ec82d7851a0b5e13782d7981e0b5e5dd82d796222ea2014cbb900532aa4014c5d700530b4c014cb5500532d3c014c18500532eac014c03d00532e8c014c24b00532054014cba700530fec014cb9f00530fc4014cbb1005300fc014c3630053118c014c467005303fc014c2d700531054014c25b005300a4174c21905d3087c174cba505d308d4174cbb305d305b4173c2e707c10b5e1a082d797560b5e40a82d7974e0b5e22c82d785820b5e5d482d796220b5e10082d784fa0792169cbb905a70614169cbab05a72aa4169c03d05a72e8c169c24f05a708ec169c24b05a72054169cba705a70fec169cb9f05a70fc4169cbb105a700fc169c36305a711a4169c45905a7118c169c46705a727ac169c9ad05a71084169cba105a72ecc169cba905a72124169cbbb05a70b4c16bc2d705d31054174c2c105d3084c174c4f305d30f2c174c28f05d3142423042d797660b5e5d382d7973e0b5e01f82d7860a0b5e51b82d789ba0b5e10c82d784260b5e16b82e983b20ba60da82e985ba0ba608a82e989ce0ba60b6832485af09bc16bc0ff04b500f60c2803d975600f65dc803d955200f62eb803d847600f6125803d902a00f65d3803d87f600f65cf803d87e200f65d8803d86c600f622c803d88ce00f65d1803d807a0b5e4f582d7935a0b5e21082d797660b5e5d482d7974a0b5e42482d797760b5e16982d785ae0ba616082e9882a0ba618282e9946e0ba60f482e9836a0ada16bcbbb05af2e9c16bcbab05af13d416bc19105af08e416bc4eb05b900f60c2803d975600f65dc803d955200f62eb803d847600f640a803d974e00f61fd803d973e00f61f8803d976200f61b1803d88d200f622c803d88c600f6233803d969e00f65aa803d868200f6148803d882a00f6160803d974200f65d4803d974a00f6588803d846a00f653a803d94ca00f65dd803d881a00f65d9803d807a0b5e14182d78a160b5e28482d7831a0b5e0da82d7859a0b5e00882d7851a0b5e03d831c85230c14148ca37054d06160c28291858a2e820c2c185052308545d14185886a06161fd8185973e06165dc818595520616234818588c60616188818585d20616183818586ba061640a8185974e06165d1818585ae06161f68185975206165ad818593b206161188185830a0a465d08291852213fe12384ff89e213fe05f84ff8e0613fe1128266886b10d45d244fb84ce13ee02881ea8987130c5d243fb97720fee27b83fb83160fee21a8ba48317205c0c5cba7031711a40c5caa90317207c0c5cba30317062c1fdc3ed07f72d5c1fdc5d707f708541fd418b83162e8227bcbab103d02f605e8ba489eb1eec27aca6509eb108427acb5709eb0d0427ac4f309eb0afc5d444f3977613ce169820089e30954278c1a709e3092c278c22702750fce5d983f3935a0fca194c329174513be72884ef8676394a190c1a506431594190c32104f5011e15e8047808e045201ecb9f007b2e8401ec0bf007b2ecc01ec209007b) (q (ReplayFast.packedGroup 6 0xec2009c0131bed008601084be81af348c06bcd2501af038c06bc0d7174d06be3ac81af835e2e720bcc17917410606393818183022eaa0acc4a11749049609281588437127c5d04201868e2e8a065c0cb1749069e3dd84d68137086404d418b85522e920c2c2b31749054e28083e8823703e422b40cf82a62e82046c485173902165888270807f3d1c01fcf49007f136c79f403d85da0c72017c40f005f303c206402b84d200ae1978bb2805300a4015c02b005f03e4017c02f007b2eac01ecbb9007b046c01ecb9f007b130c0c5402f805e00f65cf803d903e2ee2017c029005f2e94017c03d005f00ac017c467005f00fc017c02f175100fe100803e805f2e8c017c7bb005f03e4017c4bb005f033c017c543005f0a9c017c02f010b174c042c073010b0234042c9ad010b0afc042c2dd010b2ecc042cbbb010b138c0f4403f975200fe5dc803f903600fe014803f90d200fe1f8803f974a00fe5d1803f807a00fe1ee803f8f7600fe07c803f810a00fe25d803f805600fe01f818586c60616234818588c606162338185860a06160378185882a061616081858436061653a818594e206163c981858a8a06160c281a7878e069e14181a7834e08e65dd823996be08e607b841a830b175c0c2c23b030b092c0c2c185047302441734185830a2e8a10dc363043700ac10dc4bb04370c1410dc41504370b0410dc02904372e9410dc7bb04372e8c10dc4a9043701bc10dcbb90437206c10dc81f043721a410dc03d043703e410dc0850437119c10dc21b0473175c11cc23b0473092c11cc23504730afc11ccbb304732eec11cc4dd030b0b740c2c18504ad086e1f8821b9762086e5d1821b88d2086e1e3821b825e086e10d823987e608e65ce821d834613ea10dc4670437137410dc4e104372eec10dc1a704372d7c10dc9d916b5080605f8ba0830b03fc146411b807a046e25d811b8056046e234811b9756046e11e811b8612046e2eb811b89861222042cba9010b021408dcb9f06dd033e2a080cf86ee033a080c4bb02031724080c34116ad02161b180858056021625d8085810a040601e810180520406233810187e204065dc8101817604065d88101946e04065d181018436040614881018a8604062a08101805e040604681018ba604060398101935a040616e81019766040622d810183d204062718bba807b12ec01ec02b007b00a401ec363007b119c01ecba7007b021401ec03d02032e7c080c3f102032ee4080c0bb02032ec4080ca2d020328cc080ca3702032e8c080c21b02030a44080c5410203174c080cba502032d5c080c23502032ecc080cba90203116c080cb1702032eec080c1330203051c15b40f987a6033e10e8baa810b0c1405d403d974e00f6014803d902600f65d5803d843a00f60e08ba0805f1504017c5d3005f087c5a7402b805200ae234802b972a00ae5d5802b843a00ae0178306805311a4014c02900572e54015cbab005700ac01ec307005f0b145d0402b842a2e8a014c02b005300a45d3402b830a00ae5d5802b97722052014c36300532ee4014caa900530fec014cb9f00530fc4014cbb100530614014cbab00532e8c014c029005700fc015c46900571164015c4630057119c015c03d005703e4015c0dd00570fd4015c10100571084015c9eb00570b24015cba10057053c015c00f00570f1c015cba9005704c4015c067005700bc015cb5500572d3c015cb11005700ac042c415010b0214067c2c1081900ae231802b88d200ae0a7802b80ce00ae5d1802b977200ae233802b852200ae10c802a810b2eec042cbb9010b2aa4042c415010b0b04042c201010b09b4042c267010b021413b402f977200be554802f8ba600be2af802f805e033e20a80cf8582033e067811b9776046e13b840c819f2ea4067cabd019f2c44067c271019f106c067cb5b019f046c067c0cf08ed069e12981a784ee069e0a281a79776069e58882f0805f0c14017ca37005f152c017c541005f00bc0d3c3db034f086418e4101977204060c281019756040640d810187f604065cf8101807a040607f810181f204065dc810187e204065d88101830a04065d5810197460406014810188d2040622c810188c6040608081a7860a069e51681a7834e08e6139823984ce08e60428238834f2e8c0d3c259034f068c0d3c1a7048b2e74122cba5048b0524122c113048b2ea4122c07f094104061fd8101973e040601e810181f204061b18101977204065548101830a04065d5810197460406014810188b2040605d8101882a04061608101820209161338245810a091611c824587a209161ba819084730a1c11cc27d04730b7411cc239048b21245d4403d805200f60c2803d975600f61fd803d973e00f61f8803d976200f65dc803d955200f61b1803d88d200f622c803d88ce00f601e8245848a093e20a824f8592093e182824f946e093e5d1824f836a093e127825b8842096e147825b822a096e12d829383aa0a4e13a8266851f02fc5d0425b822a096e0ec825b8a82096e0398292849f2e7c127c3f1049f2ec4127ca37049f0c14127caa9049f11a4127c467049f27ac127cba1049f02fc127c115049f0764127c291049f1504127c5d3169d091601e8245805209160c28245975609161fd8245973e09161ee82459772091601f824588d2091622c824588c6) (ReplayFast.packedGroup 6 0xe8407ec3bb01fb0e4c07ec3b901fb40fc07ed03d01fb3ff407ec0fd039308e40e4c32b03933fec0e4c22d0393090c0e4c19f03930f4c0e4c1b7039307e40e4c15d03910c26184830e865b058c1df432597620c9679e8325865a0c921f5cb8f04690fa66ac83e981ea355a192cf4b06490f8e4d682aa863306a41f042d7819a05ea154cb8105532c44164429f82c20f5a0b3c167053f0a141fe403f89de0aa2015c02b007d073e18c81ce83570b5c0d5415f8056057e277815f8632057a09cc4ef02730c6409cc02b027102562778095863202520fbc2d703ed04d618c813482f70c640bd41c980560a7a0dec02b0379002e015800a833f13bc0cf400d801a072627781c887c313bc72d43d780563c4a1e9c2d71f31004e0098e10804300846ef43d18026384a1e6c4ef1cbd0f2e2778e62877f00ac78b43b180563c6a1d0c2d71f350e4e16b8f9c86ef00846ee43758782121a181cd5906050b3e21882ce82671d5c099c74b02650dbe1ce84dc86bb0e4422e434787220d1e1d0814c865f02fc133432792fe1052192cf2d064b3d1c18fc2d7063d07e615181f8863f3d9426a42f582122e92134c22f04d3231c257400d8026003670c800c80270084009cde7002500ae0158269976209a613482f585ea2eca010c0210633365418cc10d1b250bd617a8319863e2e72184c43b07690c0e3838ba885ff3cdc17fcf4f05ff3d4417fcf3d05ff124c79842f787720bde12182f79ffa1302179c8a9064d0ba626f82e989ca04ba173c8a717390b5e7ca82d787563e4a169cbb91029042608482d39876032a084c425021304ec084c109045d06be0d78ba485932d54164cc5f16ad0b1e5cf82c782ee0f8a159ca3705672ec4159c05b17450ab607c82ad8f760c1a148c5610521083e03f820f841e0522062c0c5091d0aae5ca8b4e81ff03fc24d42a997520aa675682a9899a0f5a137cba704df09bc154cc0f05190a661b1829988ea0a662398299874a0a660bb829997620a664c48b9e84ff2e7c13fc17704ff09fc088406d977601b603682998b4e0cc213fcba104ff109c13fc14f04ff11cc025c0630097012c268415788fa055e2118157884e055e1198bb281b701f406dcb9d01b701fc06dc15901b70a6c06dc22f084902b64b580ad92e202b64b780ad86022ec204fc989013f0d8c04fcb9f013f05dc2364007800e2ee203acb9500eb26b45a940079742001e40f8007843e001e0d280078962001e039800789ca001e5d28007973e001e05f80079722001e04f8007969e001e553800789da001e2738007815a001e0038075977601d60bb807580ea036e06380db84e2036e12c80db974e2052063c177018f036c063c303018f0f7418c4075800e01d65dd807580ea031e03980c78962031e0d280c78a6a031e29180c7818e055e22a815785c6055e2298156818f031c13fcba7102909ae1f38156813f2e7c04fc0bf013f001c04fcbbb013f139c04fcbb3013f01d404fc073013f12c404fc1a5013f11f404fc9ad013f05dc04fc09f04d72a9c135c4ed04d702b4135c81504d72e9c135c0db04d714d4135c52304d7031c135c45504d7055c17140db88e2036e23680db87ce0b8a063c0c701b709d40f440c78866031e13581e8815b10f4056cba71029027e23e809f89ce027e5d9809f935a027e5cf809f82ee027e05f809f800e027e5dd809f9722027e03a809f89ca027e039809f8962027e0d2809f843e027e5ab809f8682027e04f80ad87ce02b606380ad85c602b2063c471018f14d4063c523018f07a4063c40f018f1034063c27f055902b640d80ad902a02b621e8ba6813f2e7c04fc1d1013f044404fc157013f0fd404fcba71029001e0398007834a001e003809f9036027e40f809f973e027e5d0809f858a082a003cb91000f2e94003c4e7000f2ecc003c4e5000f12c4003c1a5000f01a4003c007013f087c04fc2ab013f0cec04fc2e5013f0aa404fc9af013f269c04fcba1013f2ea404fc0c9013f03dc04fcb11013f0afc04fc779013f08bc04fc783013f205404fcba7013f207c04fcaf1013f2bb404fcb9f013f05dc04fc0bf013f0f8c04fcbb1013f031c04fc421013f02b404fc259013f014404fcb9d013f228404fc09f01b70da406dc0db0533231c14cc925095d096612c825784e6045204fcbb1013f228404fc411013f102404fc09f04af190c1c940c79762031e07c80c78f1e031e3c880c784ae031e19480c78972031e0638299973a0a66050829991420a6614c812c855b20545d342ab89ca0aae0d282ab843e0aae5d082ab89da0aae15f8ba885532e44154c17117510a66460841084e30144138c05b04e312345d8410f973e043e02d810e830329945ab4179856e05e613b8179984a152207bc0f71751044e0bc8112820b2ea4082c10503032c5c19e40979762025e04b81818812060645e84ae82f31eec5d240f7962203de4248270810b03dc042c085175104360bc810d83022e7a063c05b018f0a645d840b5973e02d615080b5818e02d605a810d87ea0436126810c85432e7c150c2bd05430454150c0d504990a6625c829980a20a6617982fe852b014414ac2f306d10a4e163828e85230fac148c0c7052310ac1e6428f842a0c1a12dc11504b7011c268424f8866093e207824f8af20a82122c295208103ce0798ba882cf0a640b342398532))) (q (ReplayFast.packedGroup 6 0x1060288041822a010602081e480fb11345dc404181b201060dd80419766010603e8041813601060a88041808205f60be825782520d1a11bcba3046f2e7c11bc0bf046f068c11bc051046f079411bc257065d089e5d28227884a089e61d842e83f326ac1f741ed974a07b651481ed945e06a609980ca82c32ea40b0cba502c312540b0c82702c1058e2048bb082c330ec21240ed88fa089a074c27303d9013e02780e980c6053a06fc9e70841030e1aa81f8816f2c445ad40b3973e02ce18280b38566096204ecba5013b1eec04eca65013b108404ec13b013b043410d4099853a073a002c0c3000b2e94002c0e7000b03a4002cba9000b2eec002c849000b2c44002c0a1000b2e7c002c0e3000b0714002cb91000b2b84002c09d000b08c4002cb9d000b1124002c1a3000b0144002c6a7000b05dc002c4ed000b0a84002c237000b0894002c3f3000b02dc002c005013304c404cc0990e110276772809d9d5a0276735809d9c3202761bb809d9be602765d2809d97520276266809d9c1a027617c809d879a027673b809d9a7e0276207809d839e02766ec809d9bde0276704809d835202761f0809d9ce602761a9809d871202760b1809d877e02761e8809d867e02761e5809d9cf602761bc809d871602760b2809d876202765d8809d85fe027679e809d97760276424809d96220276050809d81ce0276074809d871e0276551809d801a02761c6809d8016027679b809d870e02765cf809d9722027640a809d95c20276742809d88de027615c809d8462027601f809d9fee027606f809d82c202760bb809d87ae0276799809d9e9602767b4809d800202761e1809d813a02ce0b880b3866e02ce07680b388e602ce6b880b3825a02ce1ee80b387ce02ce1e080b387d202ce16b8458813b412404ecf3d013b3b9404ecead013b39ac04ece19013b0ddc04ecdf3013b2e9404ecba9013b133404ece0d013b0be404ec3cd013b39dc04ecd3f013b103c04ec1cf013b376404ecdef013b382404ec1a9013b0f8404ece73013b0d4c04ec389013b058c04ec3bf013b00fc04ec161013b0f5c04ecf33013b3d2c04ecb9f013b05dc04ec849013b2c4404ec0a1013b03a404ec0df013b3fdc04ec38f013b2a8c04ecb91013b29c404ecbb3013b108c04ec473013b0f7404ec3e7013b0fa404ec0cd013b0274059c7b701671ee4059c79301670fcc059c4ed016735c4059c1a5016706c424b409d9dca0276735809d801a02761bb809d9be602761e8809d9c32027619f809d8796027673d809d871a0276005809d974a0276266809d9c1a027617c809d879a027673b809d86f202761c5809d82ca02761d8809d86a602761c4809d82c602761df809d9e6e02761c3809d9762027617f809d9ed20276000809d973e02760bb809d9fee027679e809d884202766b8809d88860276059809d82f6027619c809d83960276398809d81fa0276396809d8996027604e815887872e941e1c7bb078729941e1ca7d05e9039e5d480e79776039e42480e79622039e05080e79722039e22d80e78552039e5aa80e794d6039e23e80e781ce0f0e07983c381da0f0e22183c384220f0e35783c3878626ca04bc477012d1026496840987ee102608b8409881211de61c840282332ec408ccbb9023328b408c413f946604fa23acbb91029103e0dc840e86472e7c191c1b3065d046620a811982321042032cb9f00cb0dec032c15500cb0b34032c06506470634191c32308eb014412d43f386760fce17280c887c7298c1f14383890e06aa192cbb3064b29c41f941b3973e06ce5d181b3897a06ce02d825883632ec40d8cead03630ddc0d8cdf303630f440d8cba9036313340d8ce0d036306cc0d8c3cb036339ec0d8c35903630e2c0d8c16503630ec40d8c1b903630a740d8c1cf036337640d8cdef036338240d8c1b1064b0f34192ce77064b0d3c192c389064b058c192c3bf064b0bfc192c00d064b0e0c192c00b064b3cf4192c3bd064b00fc192c161064b0f5c192cf33064b07f4192cf4b064b0574192cf69064b06dc192c001064b067c192c22d064b072c192c17b064b0334192cd59064b355c192c705064b1c04192425184a2043a235c0e508d70cf4235c793027d11465dd845181421142234cba908d32c44234caa306790f265dc881486eb2e741bac05b06eb12e41bac2b306eb0f245d842d785ae072a18fc31f06eb0dd409641cd8372073614e81cd839e07366ec81cd9bde073670481cd839a11a67008469839611a6419846982f611a66ac80cc88cf2e7c233c3d908cf035422f446382ea2eaa230c45d0625116673980fc84bf29c403a40dd973e037602880dd84be0452024cb9f0093012406ec0dd02290d264d6834880330f6400cc01908bd115e1948b9c86bb085c1aec54b06bb084c1ae4453842e114e2a484539766114e10f83e2886b142c21ac50908b90c36031830c80db01a40364433844609ba20bc4331745074620b81d088670b740f2442b839e103e6b8829c87470e8c1d043fb82f6072a195cbbb06572dfc2374303963a0cf20fec1bd03fb3d340fec02b03fb3da40fe423985da2ef20fec001063d07e66ab81f987d207e6181846a83cf0c0c09641c9873e0f4a07ed04901fb0d2c07ec1e701fb058407ec3d701fb3cb407ecf4701fb3d9407ec1fb01fb0c7c07ec1fd01fb) (q (ReplayFast.packedGroup 6 0xb65d4802d977200b6008802d80f200b627b802d973e00b605f802d974600b6102802d859e00b65d3802d88b600b65dd802d96ae00b658b802d820200b611a802d976600b607d802d843200b6016816d860205b61ec816d83da05b620a816d858205b607f816d82da080a10cc18f08ad05b627c816d8a0205b61b8816d85ba07a207dcba901f72ee407dc4bb01f7004407dc07901f70b3c07dcba701f72e8c07dc33f01f713dc07dcb9f01f702fc07dc04901f7116c07dcbbb01f70aac07dc47d01f7040407dc23501f72ecc07dc35d01f705e407dc24b01f706d40f44079975201e622d8079977601e619f8079977201e61628079847e01e65d3881480232ee4008cba300230854008c4f700232e7c008c1770021010e333840480532e9c014c4f9005309dc014c50100530dc4014c2dd0053105c014c221005303ec1374011974600460148011842a00465d4801194ca00465dc8011859e004627b8011973e00465d38011817e004610980118432004610f80118976004611a801197660046102801186aa00465dd8011808600465aa801188fa00461c3801197620046008807980d601e6190807980f205b60b68249873a094a008cba700230864008c21300232e7c008c0bf00232eec008c38700230044124428b81b60a2e1b3828b89960a2e7ab838284932ecc124c39d04a5010e25d80438052010e10f80439746010e10a804394ca010e1aa80439776010e5d480439772010e1678043974e010e27b8043973e010e05f8043840a010e10980438432010e11a80439766010e1a0804386ee010e03580438642010e03c8043808609261c38249976209260b68249873a094a0b6cba702db01240b6c21302db08640b6cb9f02db2ecc0b6c4bb02db14ac0b6c2db02db0e040b6c0db02db10d40b6c16d049328b4124c2ef04930454124c41504930764124c2c10515010e5dd8043974e010e5d180439772010e27b8043973e010e05f80438092010e10980438432010e5d9804397c6010e20c804387ea010e08a80438222010e0ec804384de010e11d80438446010e0958043808a010e124804380860df6177837d881a0df6295837d8a120df6067837d895a0df21bbc4bb06ef00a41bbcba306ef08541bbc35506ef2ea41bbcbb906ef13dc1bbc23506ed00465cf8011817e00461098011843200465d380118a56004613b801181ba00461108011831a00421c3c049070f2e7c1c3cbb3070f0e6c1c3c035070f0f641c3c4a5070f152c1bcc0d908690dde10a8377859e0dde5328377974e0dde1a0837797760dde5cf8377817e0dde0248377843e0dde5d9837789760dde0ab837786ba0dde125837784760dde020837786ee0de60c6837980220de61ce82528023084c008c21900232e9c008c52b002313e4008c509002300441bcc2dd06f30c74137437787360dde02d837789ba105a1aacba906ab0cfc1aac84906ab2c441aac42106ab27ac5aa431397460c4e5d48313867e0c4e5dc831389ee0c4e5cf8313817e0c4e1678313974e0c4e5ab8313962e0c4e155831388fa0c4e22d8313846a0c4e102831380920c4e5cf831397760c4e5d9831384320c4e10983138a5e0c4e29f83138a720c4e017831381ba0c4e5ce8313831e0c4e01a831381620c4e1ec831386260d562238355888a1172014c35500532ee4014c4f700532e7c014c17700532ee4014c35500532e8c014c33f005313dc014c4bb00530aac014cb5700530ddc014cb9d005300a4104437782c20dde4f5842086bb2eec1aec3c706bb05241aec0cf06bb09dc1aec0db06bb00bc1aec15b06bb007c1aec12f06bb13841ae4355842a2e8a134c26906ab22f4117410b82162e7a1a9ca651749063e5d2818f9762063e0b1818f831e06a20b1cbb102c728ac0b1433f97560cfe0bf833e868f26ac1a3caa5169d0cfe5d1833f97560cfe162833f842a0c1a184c30917750b463cc82d0862305d418842178a86085e10b833f874a0cfe1928bb08673134c19cc28107d50c7e1d28bb0853b0f6c14ecbbd053b141414e42f982a20be607a841a85ef010c08841f7977220520d0c1f70341004e00982f683970f4417b4021804237d20c1c3771be505ee0bd8182826b04d40e542f7867e0f2a0e7c2f90799071e0e381ce85af2e8416bc0f5029d05f65bd817c81e703cc5dd420d841a2e8a04ecb93013909fe13f8ba0821304245d2424f849e2eea167c81517550a3e40a8baa820b0b3c5d0409f92fe027a081c103020905ce1478baa80f705cc03d402f805e2eea149c2931755054e0e1815285432e7c150c24d08fd0a7627e812e84af0e9c1c9416582ca0ec20ccc1991739087670c821d974a00fa0f3cd5703cf0d540f3420d843a2e7a0d8cde703632e8c0d8cd3f03632e7c0d8ce1903632e940d8cba703633a140d8c0e3036307140d840b1806a02c65cf80b180b602c623380b1816212d20fcc97303f1034e5d480d39092034e15f80d39622034e3cf80d394d6034e22780d3867a034e06982d080030eb4000c001041b08347b3414b871e0c7a060c79105a100de03f80378cd200de0a58bb2806b2e7c01ac035006f00dc060c0c108bd07ee0de81fb805607ee7a681fb9eca07ee7af81fb83f6095e1cf82578742095e1e982f682fb05c45d4409b835e026e10d813a80f701ec04d4041974601060248041973e) (ReplayFast.packedGroup 6 0x24c00bc151002f00c400bcc25002f148400bc37f002f00bc00bc017006700cc01140939d5a024e5dd809380f6024e5d3809381c6024e0e280939d0a024e735809380ee024e0a080939aae024e066809387f6024e1168093833e024e0db809382ba024e0de80938056024e0d580939eb2024e7ab809386b6024e1a8809385ba024e011809386f209ba020cbb300832e7c020c05100830104049c4e1082d01ae5dd806b878e01ae007806b825e01ae13b806b89ba01ae1c88022807b2e8c01ec011007b01e401ec4bd007b3cf401ecee5007b39ac01ecbb9007b12ec01ec33f007b2ec401ecde7007b0c1401ec97f007b02ec01ecba7007b071401ec183007b386401ec1cb007b39ec01ec00d007b3a1401ec359007b07cc01ec00b007b2ea401ecba5007b133401ece0d007b073c01ece77007b0d3c01ec1f1007b059401ec3bd007b08d401ecf71007b2ecc01ec81f007b2e7c01ec0e3007b34fc01ec1b9007b105401ec4a9007b41bc01ec06f007b420c01ec1ff007b29ac01ec0e1007b26ac01ecb3b007b35c401ec099007b376401ecdef007b382401ec319007b39cc01ec34b007b07bc01ec21d007b0cb401ec29f007b0bfc01ecf33007b3d2c01ec03d00d71e4c035c86900d702a4035c24700d70f04035c0eb00d72afc035cac500d73cb4035c0f300d70c3c035c44f00d73d1c035c3b500d7051c035c43b00d704bc035c35b035500f65d1803d802200f603c803d897a00f679e803d9dca00f625d803d977200f6182803d976200f64bf803d817600f6742803d9cd600f670c803d867e00f66f3803d974e00f60e2803d830600f65d4803d974a00f6266803d9c1a00f60e7803d9cee00f61a7803d903e00f65cf803d81c600f669f803d837200f6070803d9ae200f604c803d9bb200f66f7803d9c1200f618c803d9ce600f61a5803d83de00f6196803d843a00f614f803d9e6600f67a5803d839600f673d803d86b200f60f8803d82ca00f617f803d967600f623e803d94d600f610f803d801a00f60f9803d801600f61de803d846a00f67b8803d976600f605f803d882a00f6160803d805a00f6841803d81ce00f6125803d847600f6020803d973a00f60c6803d80d600f601e80939092024e03e80938896024e06d8150807b3dc401ecbb3007b2e7c01ec0bf007b2e9c01ec049007b12f401ecf3d007b2ec401ed06f007b01bc01ed083007b07fc01ec30f007b0ed401ec43b007b00c401ec28b007b151401ec4c5007b0bbc21a4031973e00c65d9803180f600c65d38031809200c6037803181ba00c60a88031858600c61668031806200f600b803d804600f6049803d85ba00f6137803d807a0642011c02f0047080c011c0230471039e83780e78976039e0ff80e7878e039e0a480e781b6039e03e80e79776039e18780e78506039e1da80e7851610ea070c21f01c32e8c070c07901c30cfc070cbb901c30044070c4bd01c32ec4070c97f01c3207c070cb9f01c32ea4070c4bb01c32e94070c23501c32ecc070c0bf01c30c14070c0bb01c32e9c070c04901c31054070c2c101c312a4070c06f01c32d54070cb1101c32eec070c0e701c308ec070c0e101f7142407dc50b01f7131407dc0dd01f70bbc22e40e1843e038625d80e1974a038611a80e19766038603c80e1805a03861ce854481bb2e7c06ecbb301bb01ec06ecba701bb12f406ec06f01bb149c06ec4f901bb142c06ec2dd01bb0374070c26f01c30634070c0d501c3038425540e79776039e1e380e786de04ba03cc02d00f312ec03ccba900f30cfc03cc35300f32d5c03ccb1100f32eec03cc07901cf0b14073c17f01cf08fc073cba703ed01e65d48079867e01e625d8079974601e61a9807996ae01e65888079820201e65dc8079802201e6182807980f2039e08680e7974a039e3dd80e78842039e16a80e78a52039e25e80e78406039e5d880e785820c9a03ccba900f30cfc03cc4bb00f32e8c03cc35300f32d5c03ccb1100f32eec03ccb1700f3040403cc3e300f32ecc03ccbb900f3004403cc30500f32e9403cc7bb00f313dc03cc81500f32e7c03ccba700f302fc03cc20500f3105403cc2c100f314cc03cc52900f312f403cc53d00f301ec03cc20300f3063c03cc2ed00f303745ce402d802200b66028ba280232e94008c33f002312ec008c011005b03e4016c7bb005b08d4016cbb3005b00b403cc39d054d00b619f802d897600b6008802d81f200b65d4802d8f7600b6229802d846a00b65d9802d974600b622d802d977600b627c802d8a0200b61b8802d83d200b60168079974e01e60da8079873a0ada016c33f005b2ee440a40118976004611a801197660046008802d805a01e65328079873a0a9a016c02d00f3043403cc01100f32ea403cc4bb00f32ee403ccb5700f305fc03cc4f700f3108403ccb9f00f3209c03cc32900f3089c5ce402d802200b625d802d846a00b65d9802d805a01e65328079873a0a9a035cba900d70cfc035cbb900d713dc035cbbb00d7039c035c84900d72c44035c1f900d71084035cb5500d3275c079402d802200b65d4802d897600b611a802d976600b65dc802d974600b65ab802d88b600b658b802d977600b603c802d89ee00b65cf802d817e00b6102802d805a01a6034806b80d603ee0d280fb81f605b6100821881f70e74275402d8976))))) (q (q (q (ReplayFast.packedGroup 6 0x13401acbb1006b0abc01ac03500df02c4037c3d900df0e54037c21300df1064037c0d908c101365dc804d9752013619f804d974a01365dd804d9092013659a804d954a0136570804d88a20136195804d814e013616880a880832eec020c84900830814020cb3500832a8c020c4ed00830cec020c25900830fcc020c1b3008311a4020c05500831e4c020c77d0083048c020cbb1008328b4020c3ff00831084020c9db080500f65dd803d834a00f613d803d862a00f6276803d976200f619d803d84b200f6179803d88d200f602a803d945a00f61ff841080672e8c019cbb9006702fc019c01100672e94019cba7006700b4019c3530067087c019ca7100672ecc019c4f7006700cc01ec277007b0e742a54033974600ce0088033974a00ce5388033976600ce0d28033843e00ce13d8033862a00ce5d8803385e600ce5dc8033802e00ce2768033867600ce5d38033817e00ce1028033954600ce5d48033867e00ce019803d909200f61f9803d88d200f63c9803d84b200f6516803d884200f602a803d8e4200f6394803d84d21042019c1ff00670c3c019cba300670044019c1a500672e94019ca7100672ecc019c21f00670c54019c32100670d4c019c2850067005c019d0490067420c019c033007b0eec01ec3b520dd00ce5d180339dca00ce0088033974e00ce75680339cd600ce70c8033975200ce5d28033899a00ce00980339cf600ce742803386b200ce1c5803382ca00ce5d88033977200ce5528033818600ce15d803381c600ce69f8033819a00ce0e38033838a00ce6ec8033804200ce7068033839e00ce73b8033869e00ce1c48033865a00ce17f8033817e00ce79e8033976600ce21e80339ee200ce6b8803387f600ce6f88033807e00ce14f80339e6600ce7a580319cd600c600980319cf600c61ac8031871600c60b28031801a00c60f98031801600c679e8031877a00c66f38031845a00c60cf8031884600c61718031809a00c61268031836e00c61ab803182ba00c60d5802b837a00aa00bcbb9002f0cfc00bc01700632e7c40f40178022005e5dc80179752005e19f80179746005e05f8017840a005e5d28017846a005e53580179766005e00b8031860a00c625e8031896200c62548031882a00c605d8031976200c65d38031805a00c60978031806200ce5dd8033909200ce588803380fa00ce55f803396aa00ce19e8033889e00ce3eb824680632e8c018c35306dd005e19f80179772005e40a8017867e005e5dc8017903e005e5d2801794d6005e5dc80179752005e19f8017802e00c60188033909200ce588803396aa00ce4d58033806600f6079803d93ae00f6108803d884200f63c980a880672e8c019c01100672e94019cba70067005c019c031006702fc019c02d006708d4019cbb300670d4c019c179006703e41aa4031817e00c65d18031974e00c60088031805a00c61a98031974a00c611a8031976600c610f8031977600c613b8031873a152a00bc011002f2e9c00bcba9002f0cfc00bcba3002f2e9400bc235002f2ecc00bca6b002f2ee400bc0bf002f081400bc21f002f069400bc27b002f0c5400bc01700630984018cbb100632124018cb1100630fcc018c33b00630bcc018cb5500630cf4018c79300630964018ca2d00631084018c9e706d100b60ce8498802f2ea400bcba3002f004400bcba5002f08d400bcbb3002f069400bc21f002f09ec00bc315002f2ec400bc2f3002f02fc00bcba7002f10f400bc261002f06b400bc321002f07fc00bc30f002f2eec00bc0e3002f3a1400bc353002f3dc400bcbb9002f081400bcee5002f420c00bce6b002f386400bcba5002f133400bc013002f39ec00bc359002f3ab400bc38b002f059400bc00d002f07cc00bc00b002f3cf400bc3bd002f2ec400bcd3f002f06e400bc1c5002f41bc00bc3b5002f379c00bc259002f10ec00bc183002f015400bce0d002f046400bc1cf002f113c00bce77002f023400bc34f002f04f400bcd71002f0e2400bc1c7002f05ec00bc3fb002f0cb400bcdef002f08b400bc2ff002f00fc00bc19f002f0a7c00bc1b7002f3ccc00bc15d002f3d2c00bc1bd002f00ac00bc1ab002f0d5c15040119772004619f80119746004625d80118022005e1828017805a005e03c8017897a005e5d8801792fe005e05d8017974e005e40f8017973e005e00b8031858a00c6248803189120c4200bc33f002f2ee400bc81f002f2e7c00bc177002f3b9400bc4bb002f2ee400bc011002f0c1400bcba3002f01e400bc4bd002f2ec400bc97f002f02ec00bcba7002f0cfc00bc81f002f2e7c00bc0e3002f34fc00bc1b9002f02fc00bcde7002f071400bc183002f105400bc2c1002f3a1400bcf3d002f12a400bd06f002f01bc00bcba9002f420c00bc1ff002f39ac00bc00d002f012400bcba5002f386400bc4cd002f08d400bc1cb002f383400bcbb3002f3dc400bce7b002f073c00bc07b002f0d6400bce77002f07cc00bc34f002f002c00bc1f1002f059400bc3bd002f00f400bc101002f0aac00bcb57002f116c00bc47d002f2eec00bc30f002f35c400bc3b5002f026400bc1cd002f10ec00bcdd9002f0c6400bcdef002f39cc00bc34b002f07bc00bc21d002f0cb400bc29f002f0bfc00bcf33002f3d2c00bc06b002f092c00bc23b002f010400bc18d002f) (ReplayFast.packedGroup 6 0x24018c03100832e8c020c011008302fc020c02d008312a4020c4b1008304bc020cc0500832e94020cbb100830994020c1eb00830144020cb9d00830dbc1924031976200c6008803184ca00c65d18031817e00c60168031801200c65dc8031840a00c600b8031975200c619f803180d200c6018804190920106588804183360106210804197660106020825880632ea4018cba300630cfc018cbb90063005c018c0bf00630044018c26500632ec4018c06900633b94018cead006339ac018cba500631334018ce190063004c018ce7b00632054018ce8500630d64018c38b00630594018c00d00630e34018c00b00633cf4018c3bd006310f4018cd3f0063038c018c1b9006300b4018c1c500630024018d083006307fc018c30f00630134018c4210063379c018c2590063060c018c05100633834018cb9d0063073c018c22700630c94018c161006339dc018c825006301d4018cb5700630d3c018cd5900633dc4018cd7100632a8c018c2f500630e24018c0cd00630264018c15b0063132c018d06f00630cb4018c17b00630fec018c3af00633cc4018c3b500630bfc018cdef00633d2c018c43b006300fc018c29f00633cb4018cf47006306ac018c35b006304bc018c321006101a65d28069945a01a65198069845e01a612c8069844e0d92026cba3009b0044026c265009b02fc026cba5009b005c026c04d00d32ecc034c9ad00d309c412c404d802201365d1804d9772013605f804d84ca0136016804d80120136102804d84b2010619f80418e5201063908041976201065d18041802201065d28041802e01065dc80419752010602a804180a20106020804d973a01361d5804d93ce0136113804d89ba01365a7804d95460136084804d84d201360ad804d88220136097804d875e0136179827a80132e94004cba900132ee4004c01700130d1c004c33f00131eec004c00900872eec021c84900872c44021c2bf008705c4021c42100872a8c0344009974600260088009817e00265d48009867e00265dc8009974a00263dd8009902a00265d38009805a00261028009802e00260048043835e010e0d18043834a010e21780438276010e09b8043973a010e3c2804380fe010e0f68043807a010e05880438286010e02c804380860136550804d84ee0136017804d9092013606f817080870db4021c1f5005d00f65d2803d885e00f63c2803d82c600f60c7803d9546032a004c01100132ea4004c33f00132ee4004cba300132054004cba7001302fc004c02d00130814004c01700130994004c03d00130024021c4bd176100265d28009816600263dd8009925a00261fb8009980a002625e8009896200262548009825e0026004804383d6010e02a804380a2010e1b480438806010e5ce8043914e010e08b81a880830144020c36900830b9c020403d802200f6132803d974600f619f803d977200f640a803d974e00f605f803d807a010e5d8804380b6096201ec0bf007b2ea401ec33f007b2ee401ecba3007b004401ecba5007b1eec01ec815007b2e9c01ec265007b02cc01ec017007b0fdc01ec50d007b00f4021cbb3008726b4021c25f008705c4021c27100870d04021c115008709e4021c26d040500f65dc803d867e00f65d1803d802200f640a803d974e00f601e80438a72010e1d78043838607a201ecba3007b004401ecba5007b0cfc01ec7bb007b005c01ec0bf007b2ea401ecbb9007b205401ecba7007b099401ec0b3007b0fdc01ec92d007b081401ec03d00871534021c39b0087010c026c055009b0144026c369009b100c026cb9d009b229c026c117009b08bc113404381d2045201ecbb9007b0cfc01ec011007b02fc01ec815007b2e9c01ec265007b06cc01ecbb9007b2e8c01ec011007b2e9401ec03d00872a8c021c92d008702fc021cba900870cfc021c7bb00872054021cba700870994021c0b300870814021c01700870134021c42100870964021c84700870154021c05100870104021c043173901365d1804d8022013605f804d97720136102804d9752013619f804d974a01363dd804d902a01365d3804d84ca0136059804d925a013601e804d9546013600b804d8e420136394804d84b201065d2804180aa01060288041880601065ce804184d2089a01ec33f007b1eec01ec017007b2d5c01ec3410625005e1a98017898e005e5dc8017867e005e00b803d973e207a00bc177002d00ce5d3803381aa10ca00bcbb9002f0cfc00bc01700672e7c40f40179772005e19f8017902a005e5d180178066005e25e80179762005e00b803d807a0106020804d835e01360d1804c80832ee4020cba900830cfc020cba300832e94020c03d00832eec020c8490083207c020cba7008300cc020c4bd00832ec4020cc05008302fc020c01700832cd4020c4ed008307ac020c03500830144020c797009900f61a9803d974600f6019803d896200f6254803d802200f605f803d974e00f6016803d825e00f65d2803d94e200f61b78bb280672ee4019c33f006700cc40a403589da00d619d80e480670cfc019cba900672ee4019c21f00670d4c019c01700672e8c019c0bf00670814019c01100672e94019ca7100672ecc019c4f7006701ec019cb3500672e9c019c02d00670124019c033006b2eec01ac849006b00f401ac041006b06bc01ac1a3006b)) (q (ReplayFast.packedGroup 6 0xc62e48031844600c613b803185c600ba00cc41500330b041984017974a005e39480178e42005e0868017973e005e05f80178012005e1658017902a005e43d801790d6005e5d38017878e005e00b8019894e0066105801984c600665ce8019835e00660d2801989a6006610d8019827600665d98019843e006659e8019969600660ac8019886200660678019844a00660ad80198bba00660988019825e006600c80318b4e00c65d88031977601f200bcb9f002f02fc00bc009002f0b2c00bc5d5002f052400bc07f002f005c018c031008306bc09d4031801200c600b8031973e00c605f8031859600c62ea8031829200c603f80318ba600c625d8031878e00c61338031867600c60818031808200c6106803183d600c65ce803180aa00c602d8031976200c61928031853600c606d8031884a00c6018804384d2010e03e8043945a010e20180439776010e1d5828280830024020c2cb00832e7c020c0bf0083099c020c33b0083040c020c01700831754020c14900831724020c55f008312ec020c0490083046c020c031008308dc020c32300833014020cb9d00832ec4020c13300830c94020c07d06b900c60048031859600c65cf8031817e00c61918031801200c61658031831e00c611b8b9c802f2e7c00bc0bf002f0b2c00bc5d5002f052400bc5c9002f174c00bc561002f157c00bc4bb002f012400bcb3d002f299400bca71002f296c00bcbb3002f01ec00bc0db002f041c00bc15b002f005c018c03100830abc020cbb100830e64020c07d00831054020c2c100d500c65cf8031817e00c60a4803181b600c603d8031801e00c61e38031809200c6602803183ba00c6109803186ba00c608a8031863a00c603e8031872a2ec200bc15b002f2e7c00bc07b002f02fc00bc049002f099c00bc323002f089400bcbb1002f0b5c00bc07d002f01140354009867e00265dc80098012005e5cf881e802309dc10b4009867e00265dc8009903e002600880098012005e1628017817e005e13180178676005e5d2801782ea005e5d480179772005e00b8031868e00c619f8031808200c643a80318062010e5dd80439622010e0cd8043857e010e0b8804381ee010e5d980439546010e079804388f2033a018c04100630024018c0f900630b14018c175006308fc0184041974601060088041801201061628041841601060d28041833a01060d78041817e01065dc804182ea01061028041974a01062538041973a010600b80419752010619c8041827601065d98041842a01061078041891601060678041885a010620c804182e2010612d8041803201065dd804183be010601e817880132ee4004c33f00130024020cb9f103d00260bb8009867e00265dc8009903e00265dc8009867e00260048041974e2052018cba700630cfc018cbb9102900265d18009802200265d28009817e002600b80099752002619f8009805a0026018800981f200260208009834a00260048043897a010e180804380b6010e058804387b2010e0f1804381fe010e0e18043850e010e03080439622010e0cd80439766010e1d781a680132e8c004c0410013068c004cb9d001306bc004c03100132e94004cba900132ee4004c01700130d1c004c33f00132ec4004c00900872eec021c84900872c44021c2bf008705c4021caa3008703cc021c9c1008726fc021c21100870ac4021c0a9008702840604009974600260208009834600265ce8009974a00265d88009864a002600480438062010e07c8043873a138a020c33f00832e8c020c01100832e94020c031008303e4020c0bf00832ee4020c20500832ea4020c01700830d1c020c26500830d14020c33b008307ac020cbb100830154020c04100872eec021c84900872c44021c2bf008705c4021c46900872a8c021c0f3008728b4021c3ff0087275420140418062010607c8041974601060088041974a01060048041868a01065d88041817e0106132804183d601060288041973a01061928041805a010602080438962010e254804386de04ba020c34500832ec4020cba300830044020cba5008302fc020c265008307ac020c05100832e74020c325008300b4020c39d056d00c60088031974600c605f8031805a00c60048031974a00c600b8031977200c65d48031867e00c602080318062010e0d78043834a010e26980438276010e5d9804380fe010e03d80438086013625e804d816201361ec804d873601360bc804d8832013606c804d89ba0136109804d82a201361b8804d82520136185815280870044021cba900872e8c021cba500870cfc021cbb900872054021c017008700c4021c1a300872e74021c1af008704ec021c667008701fc021c42f00871e14021c4d300872ecc021c0bf008700b4021c04100870024021c1a5008709dc021c13700870814021cbb100870e64021c04d00870164021c1790087077c021c1d70087042c021c047008700cc021c4810085016605f805983ba01660e9805982160166023805980660166240804380860542026cbb1009b2e94026c849009b0afc026c171009b1084026caa3009b0bd4026c9e7009b1c84026c269012d010e1f38043822a010e12d80438096010e02c802e80632ea4018c33f00632ee4018c01700630044018cba500630104018c0bf00630994018c1b3006101061a380428063) (q (ReplayFast.packedGroup 6 0x420c011cff7004739ac011c45b00472eec011c30900470a240d8401d803a008e0258ba2803b007440f401f883e08a200ecba3003b012c00ecb91003b2e8c00ec04b003b011400ecba5003b007400fcba710290076004801d897600765d1801d82ae0076163801d976200765cf801d82ee007605f801d846e0076024801d973a00760c6801d80b20076450801d89a60076538801d801e00760a7801d84ce0076080801d803a007e00c801f9752007e02b801f88b6007e5dd801f818e007e1cb801f80a6007e011801f83d2007e109801f8a56007e5de801f803e00ba011c39700470eac011cbbb00472e7c011c05700470124011c3050047149c011c3690047008c02dc363096d01660048059973e01660bb8059817e01665d98059873a0166103805984a601660c4805987020166048805980be016605a8059883a0166111805984ce01661b8805983ba021a029c27500a713640a6404597460116022804b9756012e10a81c0808b12ec022cb9f008b2e8c022c2c7008b2ec4022cba5008b2994022ca37008b05dc022c0bf008b0654022c181008b2054022c47d008b03b4022c0f1008b2e9c022c237008b2e74022c18d008b0114025c92300972284025c4d300972a84025c2670097047c025c019009712e4025c01700971004025c22b0097045c025c133014501160048045858e01165cf804582ee011605f8045976601161ce8045840e01160328045822601160c48045870201160d7804580be0116133804584461072010cdd90041010602780418096010617b812a80132e8c004c00900832e54020cbab008308540e0400980122ee201bc2ad006f1eec231400980122e8a018c431006313a42ee401181360972004c01100132eac004c009006305fc1494011903e00465d48011973e00460048011859600460088031975600c60ba817280532e94014c429005304fc117401983d600666028258802f01441ba4011973e004605f80118012004616580118022005e1528017840a005e4bf8017821a005e0ba80179762005e147801780b6005e0878017974e005e1e38017802e00660d78019834600660d28019973a00665d28019803200a625e8029805200c607c803183c600c60e1803184e600c613e803185ba00c6143803185d200c60c3803180da00c6157803196220162014cba500530694014c4d300531084014cbb300532124014c4e900530e6c014cbbb005309dc1294019840a00665d28019973e00661478019974e0066152801992fe00665d88019821e006606a801994ca00663dd8019813a00660c5801982760066424801985aa00665d98019806e00665dd80198522006602080198052093a00bc2cb002f02fc00bc28f002f2e9c00bc05b002f099c00bc27303c900460088017974e2052008cb9f0023005c008cba5002305d4008c0bd002302fc008c00900230b2c008c019002306bc008c1a300232e74008c21b002304ec008c875002300441e44019802e00665cf801982ea006605e8019817e0066004801985960066105801984ce006614080198ac200662ea8019879e00661f6801985b200665ad8019824a053a00bcb9f002f0a3c00bcba5002f005c00cc86900231eec008c0f900230024008c2cb002302fc008cba700230f1c008c031002306bc008c1a300230694008cb9d00230114008c26300230cec008c01900230044029cbbb00a72c44029c3f300a71e44029c06100a7014c034c08f00d30e74034c325063d018614b806189d20186551805986922eca029c3370bb90046008805383be014e0eb80538952014e038805385d2014e2d38053884e1772022c1a3008b2e74022c1af008b1eec022c0f9008b0024022c2cb008b02fc022cba7008b0f1c022c4bb008b1584022c5d3008b1724022c5d5008b0904022c04500a70134029cb1100a702dc029c34900a72ecc029c1a700a72ec4029c13f00a701f4029c22f00a710a4029c03700a7049420d404d834a0136165804d817e01365d3804d878e013659e804d94e201365d9804d80f601361ce804d854e0136271804d84a60136043804d83ae01361ed804d828a0136097804d85fa013627e804d81220136146804d863a013603b837a808b068c022cb9d008b0694022cba7008b2eec022c03d008b0044021c1d7006500c607c8031801200c61658031817e00c61e38031841600c61338031850200c61a280318abe00c62b080318b9200c619d8031844600c65d88031820600c600c80318062010e3be80438f1e010e1cc8043807a010e588804380fa010e07b8043816e010e1a4804388d6010e09280439766010e0828b9c807b2eec01ec277007b0b8c01740318b9200c60648031977600c613b803185c600ba00ccb3d00a5005e00b8019974a00660048019859600665cf8019817e00661478019974e00661e3801988420066424801985aa00665dd8019806200660d78019834600660d2801989a600665ce80199766006600c803d84ee00f6274803d873a094a00ccbbb00332e7c00ccba700330f1c00cca65003304ec00cc03d003310bc00cc21b003300dc00cc29100331e1400cc1ed00330064021c2e100870104021c029049d01065cf804180c601060258250803312ec00cc5c9003100c65dd8031801200c61658031973e00c605f8031878e00c6105803184ce00c62af80318ac2) (ReplayFast.packedGroup 6 0xb1400acbab002b207c00ac027002901265cf8049974e01260198049816a01260ea843c802b002400acbb3002b108c00ac46d002b2e7c00ac3e7002b0fc400ac0c7002b081c00ac43f002b110400ac413002b006c00ac2c5002b2eac00acbf5002b205400acba3002b2e9c00ac033002b012400ac3f5002b02d400ac223002b06ec00ac1d5002b014400ac057002b098400ac45d002b2ef400ac18d002b0dfc00ac121002b005405740278036009e16280279756009e40f8027804e2e8a020c30903fd00e618781fe805b0edc0ff40278036009e16280279756009e40a8027973e009e1d58027874a009e5d88027873a009e5d98027852a009e7b780279e7a009600d802597ea00965d38025857a009622a80259d0a00965cf8025875200961cb8025858a00965d58025972200965d48025974a009600b8025804a009e013802d855200b6164802d868200ba013d049004f006c013c2c5004f3b94013cead004f39ac013ce19004f2e94013cba9004f1334013c013004f39ec013c359004f0e2c013c165004f34fc013cb9f004f038c013c1b9004f10ac013c1c5004f0084013ce0d004f073c013ce77004f0d3c013c389004f0cb4013c2ff004f3764013cde7004f37bc013c03f004f0a7c013cf33004f3d2c013cf69004f095c013cbf5004f011c013c009004f0af4013c3e7004f0fa4013c0cd004f41bc013c115004f0364013c0b5004f0034013c38d004f002c013c3bd004f0004013c285004f0a24013d083004f3fdc013c4bb004f00b4013c027007335c401cc3fb007308b401cc19f007306dc01cc15d007300ac01cc0a500730ed401cc36b0073421401cc3b3007305ac01cc1fb00733d6401ccf5700730d8401cc35f00730534038402781f2009e602802789a6009e12c84ec804b149c012c52b0049005e1d580178f76005e29f80178a7a005e00b802789a60782011cb1100472124118401f8a86001e003827680372e8c00dc04b0037006c40f401d973a00761d5801d874a00761ce801d976200765d9801d93120076324801d91420076538801d8cd20076077801d86360076214801d878a0076516801d9466007609380d08037119400e400f973e003e05f800f84c6003e00d800f9762003e5d9800f818a003e5ce800f9142003e12e800f834a003e013800f8676003e004800f82ee003e1d5800f8752003e1fc800f88fa003e0a4800f801e007e0a7801f8172007e040801f8112007e041801f85f6007e0b7801f832e007e135801f8082007e239801f87ba007e126801f81ea007e033801f823a007e0c9801f81ee007e0248022803b007400fcba5003f011400fcb9f003f02fc00fc25d003f06bc00fcb91003f002400fc177003f205400fcba3003f2e9c00fc0c5003f069400fc049003f0b8400fcb9d003f2ea400fc01f00732ecc01cc6690073061401cc869007300e402cc0c700b32eec02cc2bf00b305f402ccb1100b32a8c02ccaa500b311f4029c0f300a711b4029c47100a70f9c18b4039973e00e605f803984c600e600d8039976200e65ce8039976600e6450803985c200e612e8039804e00e619d803982ee00e61d58039875200e61fc803988fa00e60a48039801e00e60a78039810200e6044803985f600e60cb803984d600e61508039808200e601c805380ce014e08e8053810a008e14e802e803f007400fcb9f003f205400fcba7003f2ea400fc2e1003f2e8c00fc01f00472e94011c045004702fc011c26300470cec011c009004705dc011c39d0047008c029c4c900a70ebc029cbbb00a7056c029c2e500a711a415f401f803a007e5d2801f808a007e5cf801f817e007e131801f84ba007e0d7801f8f76007e09d801f80fe007e00f80539766014e2698ba2808b2e7c022cba3008b0024022c177008b29c4022cbb3008b0f94022c3e7008b0e74022c423008b0624022ca65008b087c022c0bf008b0974022c263008b009c022c33b008b0694022c253008b09dc022cbbb008b0b9404240238012008e5cf802382ee008e1f2802387ce008e1ce8023840e008e2118023817e008e12e802384c6008e0138023902a008e5d18023974e008e0d2802384a6008e03d80238092008e17080238542008e21b802380c6008e14e802380ee055200fc009003f05dc00fc0bf003f108c00fc39d003f081c00fc46d003f062400fc155003f0f9c186401d803a007e0258ba2803b207c00ec01d003f2e7c00fc0bf003f05dc00fcba5003f087c00fc4bb003f2e4400fcb4f003f03b400fc101003f01cc00fc815003f2e9c00fc01f004706bc011c13b00471eec011c87f00471edc011c7b900473b94011d06f004735c4011c0231751007e5cf801f817e007e5d1801f878e007e004801f82ee007e10f801f84ce007e111801f9752007e22d801f9776007e13b801f818e007e017801f8a6a007e298801f88aa007e0f4801f84e6044200dc00900372e7c00dc177003702fc00dc3d900370e9400dc4cf00370fc400dc01b003d00de051805c803b007401bc0f9006f0ccc01bcba3006f0b1c01bcb9f006f05dc01bc01d006f03e401bc1c1006f2e4401bd06f006f12ec01bc87f006f205401bcee5006f2e9c01bc237006f063401bcba5006f00dc022c7b7008b1ee4022c157008b0164022ca71008b35c4022cba9004707fc011c00900472e8c011c2c70047)))) (q (q (ReplayFast.packedGroup 6 0x365d4800d97760036588800d909200365c8800d843e0036535800d8f3a0036153800d84a60036258800d856a003615c800d85e2003655e800d862e003621c800d954a003605a800d80a2034a005c42300172eac005cba900172eec005c84900172e44005c00d0017116c005ca6b001500365dd800d97220036552800d95c2003618b802280172ea4005cb11001701f4005c22f0017036c17c40079776001e58880079756001e42480079722001e53280078302001e0b880079546001e5528007862e03ca000c01b00030b14000cbab00032054000c00300032eec000c01b00030b14000cbab00032ea4000c00900032e94000cb9100032124000cba300030b1c000cbb100030e74000cbb300030aa4000caa300030094000ca7100030f7c000cf3d000334fc000cb9f0003379c000cb11000300b4000cee500033ab4000ce6b00030034000ce1900031334000c013000339ec000c38d0003002c000d08300033fdc000cba700033a14000c1c50003038c000c3590003060c000c1b9000310ac000c38b00033834000cdd900030594000c1cf000337bc000c3bd000339dc000c03f00030d3c000c29f00030e24000c32d00030bfc000cf3300030004003cf4b000f3da4003c007002b28dc00aca2d002b412400ac22f002b41bc00ac0a9002b00d400ac3b5002b052c00ac1a5092d001e00d8007858a001e77280079d5a001e73580079c32001e5d280079752001e26680078026001e73d80079d0a001e1ac80078716001e0b280078012001e5d580079722001e00180079776001e42480079746001e16380079762001e6f38007974e001e0e280078306001e7068007839e001e73b8007869e001e1c48007865a001e17f80079e7a001e69f8007973e001e07180078372001e21580079bb2001e6f78007807e001e14f80079e66001e7a580079ed2001e0068007871a001e0058007877a001e00080079c12001e18c80079ce6001e5888007873a001e5d9800794e2001e1ef8007804a001e15480079546001e00380159ae200561d5801582ee0056016801597ea005684180159fee005614a8015802e00560238015822a005615e801581aa00561f3801588160056837801587d200561da8015819a00561fd80fc800f2ea4003c3c1000f132c003c0ab0259000e00d8003858a000e5d58003903e000e00a80038012000e003800386c6000e00d8003858a000e5d280039752000e5d580039722000e5cf800382ee000e063800388da000e001801f8846007e0ab801f9766007e552801f94e2007e1ef801f825a007e0568ba2802b001c00ac015003f316c00fc3a5176100561d58015803600561628015874a00561ce8015859e005600d8015975200560038015976200564c4801592f200564b5801583ce00565cf8015858a00565d58015972200565d2801597660056538801587be0056004801586c600560bb801583a2005606b801597ea005615e8015897200560968015851200567728015a10600567fb80159cd600565d180159e7a00567568015801a005670c8015974a00565d48015899a005600980159cf600561c6801580160056742801586b200561c5801582ca00561de8015974e005669f8015857600562158015976600565388015850a00567b78015976200561048015838a00565ce80158332005601080159bb2005633480159142005609a80159c1a005601b8015880200566b880159be200560e780159bce00563ab8015812a005601f80159cee005609c8015853e00561a78015805600561c4801585460056196801583920056799801585fe00567a5801583fa00567b480159eca005612b8015874600561dc8015848600567fe80159ff600560b3801587fa005600a801f8f76007e3c7801fa092007e0b5801f870a007e01c801f9092007e58880a8802b2e9400ac4cd002b386400ac227002b08bc00ac4cb002b045c00ac15f002b0b7c00ac1a1002b412400acff9002b05ac00ac245002b0e1400ac169002b0dac00ac3432109001e00d8007858a001e5d58007800e00560bb8015973e207a003c007002b006c00ac2c5002b2eac00ac015003f207c00fc01b003f0b1400fcbab003f2fd400fc009003f2e7c00fc0c7003f0b3c00fc03b003f2e7c00fc305003f2e9c00fc033003f02d400fc2b3003f2e8c00fc049003f076400fc1b5003f007c14140158036005616280159756005600a881e804b2a94012c9af0465005600d8015858a00561678015803600565d28015801200561628015975600560038015974600561638015976200561ce8015976600565388015975200565198015945a00561178015946e00567b780159e7a00565cf8015851200565c880159dca005684180159fee00567358015804a00560288015973a00563348015844e005621480159ae200563db80158f7200560d78015826600560d8801587aa00562768015a0de00561f98040800f006c003c2c5000f2eac003c007002b05dc00acb9f103d001e00d8007858a001e5d58007903e001e00d8007858a001e5d58007902a001e01380078012001e5cf8007818e001e01d80078036001e1628007802a001e5d5800797ea001e5d380078066001e05a800781aa001e1ec80079762001e5d18007852a001e0da800783b6001e0ec80079246001e2598007800e150a00ac01b002b) (q (ReplayFast.packedGroup 5 0x94c007c4df066900361ce800d80020036165800d808a003a005c0050017000c005c1a300172e74005cba500170004005c2cb0017207c003cb9f000f02fc003c045002100160258005800a001e0bb8007973e207a002cb91000b207c002c001000b2e7c002c003000b2e94002c815000b0014003c0f9000f1eec003c869000f001c005c00100170b1c005cbb1001712ec005c07d00172e7c005c2cb00172e94005c00300170954005c1a300172e74005c21b00170904005c1af0017109c005c5d300170134005c0291751001e0ce8007834a001e5dd800784ee001e5d380078ac2001e2e980078b92001e01e800780861522002c2c7000b2ec4002c001000b0b2c002cba5000b000c002c255000b068c002cb9d000b086c002c4bb000b0674002c1a5000b06bc002c5d3000b0614002c13b000b101c002cbb3000b2994002ca6b000b0e74002cba9000b08bc002c253000b01f424140038002000e0018005975600160bf82928007000c002c001000b0b2c002c20b000b2e7c40f40038096000e00080038ac2000e25d8003974a000e165800398aa000e40f8003902a000e5cf8003858e000e5d38003817e000e0bb80039762000e1e38003865e000e19d80038446000e1508003846e000e00c8003973a000e10d8003800600165dd800585ca001603e8005975200160818005819200160998005845e00161b9802880070004001c2cb00072e94001c0bf00070024001c1770007086c001cba90007088c001c33b00071584001c55f000712ec001c5a90007031c001c2e3000709dc001c3ab00070e74001c02f00072ecc001c2e5000701f4001ca7100070a54001c029000728cc001c3030265000600d8001858a00065d18001800a00065cf8001858e000600080039762000e0018007813e001e003847a8007006c001c2c500072ea4001c00300172eec005c00500172eac005c00100170e74005cbb300170aa457840059756207a000c01b00030b14000cbab00032e7c000c001000b001c002cbb3000b0014005cba705a5001e004800782ee001e00d80079752001e00180079776001e5888007858a001e5d580079092001e5c88007974a001e5388007804a001e1548007866e001e0b880079546014a002c001000b0024002c01b000b2e94002c2c5000b2eac002cb91000b2ea4002c003000b2eec002c849000b2e8c002c2c7000b2ec4002cb9f000b05dc002cde7000b2c44002c02d000b2fd4002d083000b108c002c207000b11b4002c189000b0f9c002d06f000b0ed4002c005000f001c005c00b001b0034009c2bf002705c4009caa300272a94009c31701e5003607c800d973e) (ReplayFast.packedGroup 4 0x2e7c003c0bf000f11d4003cba7000f013c005400580060016002800782ee001e5cf8c48800b000c002c001000b109c002c005000f02fc003c1bf173d00165d18005800a001e1498000800b2e8c002c007000b0024002c003000b0d8c002c001000b109c002c46d000b0eac002c2cb000b02b4002c4a3000b022c002c49d000b0f3c002cbb3000b2ec4002c34d000b0824002c111000b0154002cb9d000b2284002cba5000b0014007c2eb001f00dc007c1af001f099c007c26d001f2e9c23a400b88fe2e7a003cba3000f000c003c007001702fc005cb9f1891001e5d58007974a001e00480078006001e1b180078002001e1658007893a001e1048007973a001e003800b8ac209fa002ca71000b0e745d940039746000e0258003800600160bb8005973e207a001c81f00070014001c00100070b2c001cb9f000702fc001c26300070cec001c00300172eec005c2e500170024005c42700172e94005c20f00170034005c46d00170624005c3e70109001e00080078596001a001c00300170674005c1a500172e94005c0010017002c007c0f9001f1eec007c00f00230044009c0bf0027207c5cf4011800600460d18011835e00465d28011803a00460028011800200461658011974a00460018011834600465ce801184360032007c277001f))) (q (ReplayFast.packedGroup 3 0x5dc002cb9f189100060028001974a00065d18001800e00060048001800600061b180018002002e213800b8596002e236800b8946002e24e800b9766002e175800c800f0004003c5c9000f000c003c007001705dc005cb9f1891001e00280078002001e0048007884e001e1658007800e002e5d2800b9746002e018800b9766002e001800b86c6002e236800b893a002e175800c800b0014005c0f90017000c005c0010017109c005c2cb00172eac005c23d001705fc005c1bf173d001e0018007800e002e0bb800b973e3122003c001000f1584003c003000f0024003c427000f0a64003c363000f0b2c003c49d000f) (q (ReplayFast.packedGroup 1 0x2eac001c003000b0014003c17f060d001600080059756001610a8ba280070004001c2c517550006000800390362ee2000cbb90003000c000c001000b) (ReplayFast.packedGroup 0 0x2e84000c0010007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000000000000120001001000000101020002000000000520100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000120001001000000101020002000000000520100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000000000000120001001000000101020002000000000520100000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 56, 58, 97, 113, 120, 128, 156, 168, 185, 188, 253] 0x2000000000000000120001001000000101020002000000000520100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 60 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
    exact (j7.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 92 ≠ false
    have hv : Q7.OrbitH7.ext p d 92 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
