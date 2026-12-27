import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e63ac728e3)) (.fork (leaf 0xe21a433849) (leaf 0x1398c2))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xb4d62234)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1488e0))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xeedd63aa)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1e61d439853) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd45a1246)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x10960b414)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xe21b43282d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x11f80e)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x79072)) (.fork (leaf 0x1a22c448889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe214426811) (leaf 0x12f82e)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe3bc758af)) (.fork (leaf 0xfa1d432855) (leaf 0x146685508))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x12789e)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1722a453889) (leaf 0x63e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x113e2043e)) (leaf 0x1ba36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 1 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 25 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(finish h)⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d2394718c5)) (.fork (leaf 0x1d61ec3786b) (leaf 0x13b846))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xbdd742e6)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1922a444809) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12d8aa)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xdbdb024a)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1a233c2884f)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x15687c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10e615266)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x121892)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xda1341680d)) (.fork (leaf 0x115195) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1035ff260)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1021e434839) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xe7dc8250)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1da3ac668cb)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x118e2a452)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 3 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 15 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(prev h 29 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d639c718a3)) (.fork (leaf 0xe21a432829) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb8d6a236)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee39c6b877)) (.fork (leaf 0x14624c41803) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x12c828)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xf61cc29833) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xca13422843) (leaf 0xd7da8248)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1722d41c835)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1338b6)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ee39c53867)) (.fork (leaf 0xe21bc3384f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x120810)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x12620c09803)) (.fork (leaf 0x16a2644a893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1005f93f0)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1e638c59873)) (.fork (leaf 0xee1cc33837) (leaf 0x14968b514))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xe45c124e)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x116e2626c)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 14 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d2394628a5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x11e80c)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x87)) (.fork (leaf 0x19a2b44688b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xfadee25c)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1e23bc758cf)) (.fork (leaf 0xfa1d439855) (leaf 0x144681286))) (.fork (.fork (leaf 0xb212423809) (leaf 0xdedb624c)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023f44087d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x110e1a432)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1021c428831) (leaf 0x13866927e))) (.fork (.fork (leaf 0x10a13f) (leaf 0xd0d9a244)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x13225c4a889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x105e04406)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xf61cc3583b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xeb5cf252)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb0d5a2b2)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x138840)) (leaf 0x2023846f8dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 24 4 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21a433829) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb6d66234)) (leaf 0x1622bc5382f))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x20220430841) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xf0dda256)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1e61dc39863) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd5da4346)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xea1cc1a833)) (.fork (leaf 0x1662ac51883) (leaf 0x1538f6))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x10a60d418)) (leaf 0x1ee3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfa1b42682d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xc758723e)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x640a813024043084)) (.fork (leaf 0x13625c49883) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xff5f725e)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe3bc678af)) (.fork (leaf 0xf21dc39867) (leaf 0x148689510))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe35bf24e)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x17a2ec568ab)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x114e22442)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 28 6 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xbfd782ee)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19623c45883) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf8dea25a)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1da394668ad)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xdcdb2362)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xee1cc33863)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15787e))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10fe18268)) (leaf 0x1f23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d239c72869)) (.fork (leaf 0x10616f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xced96242)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xba1540e815)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x150870))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x131832)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1468dc))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xe95cb252)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da3ac728e3)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11ae2e26e)) (leaf 0x1be36c6b85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 4 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1d61b43584b) (leaf 0x125e44486))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xbbd702de)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x2023e4748b9)) (.fork (leaf 0x15224444809) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf4de2258)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1e61cc31833) (leaf 0x142854))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd9dac248)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xda19426845)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10d613266)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xde1ac3382f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xcad8e240)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1322240c809)) (.fork (leaf 0x1aa2d44c895) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1025fd260)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xe65c5250)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ea3946a8c5)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x117e2844e)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 3 3 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 26 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 23 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 15 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 29 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da39462865)) (.fork (leaf 0xfa1b43582d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x104139) (leaf 0xc357f2fc)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x5b036)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14c868))) (.fork (.fork (leaf 0xc214426849) (leaf 0xfbdf03de)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1de3ac738cf)) (.fork (leaf 0xea1cc2a835) (leaf 0x145683504))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe05b924c)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ce2bc53827) (leaf 0x2b9))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x111e1c436)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d239454869)) (.fork (leaf 0xf61d439853) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xd259d338)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0xde19c17827)) (.fork (leaf 0x1722644a889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x10760740c)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xed5d3254)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xb2d5e2ba)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x11ee36270)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 9 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 24 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d6394718a3)) (.fork (leaf 0x1d21c434867) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb5d64234)) (leaf 0x17e2c4578ab))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x12b8a6)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d638c5586b)) (.fork (leaf 0xf61dc39853) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xd55a3246)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x109e0c416)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfa1b43284d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xc658523e)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x610a212422843084)) (.fork (leaf 0x13625449883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xfedf625e)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe3bc738af)) (.fork (leaf 0xfa1d42a835) (leaf 0x1448d8))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe2dbe24e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1de39c578a7)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x114621440)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(prev h 28 5 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ca38c62865)) (.fork (leaf 0x1d61bc3582b) (leaf 0x128649276))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x11d88a)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13623445883) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf7de825a)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xdc5b124a)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x20238440861)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd619431823) (leaf 0x134838)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1d239c728c9)) (.fork (leaf 0x1de1bc3384f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xcdd94242)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xde13c1780f)) (.fork (leaf 0x1ae2644b893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x103e00260)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14d693524))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x129822)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1de3ac678cb)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1378be)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e639c718c3)) (.fork (leaf 0x1d61b435863) (leaf 0x125643484))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xb9d6c236)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee35c5b877)) (.fork (leaf 0x18628c41803) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf3de0258)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1e61ec39833) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd8daa248)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x20230440841)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x10ce12266)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1bc35867) (leaf 0x133e604be))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xc9d8c240)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x18620c21803)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1308b0)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xfe1dc33837) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1288a0)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3cc5b8b3)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x11762744c)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 26 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ea3b472865)) (.fork (leaf 0xda1ac3284d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xc2d7e23c)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x4f01e)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xe214427811) (leaf 0xfb5ef3dc)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e23bc678af)) (.fork (leaf 0xea1cc32855) (leaf 0x144e82502))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdf5b736c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1da3345688d)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x2b5))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11161b434)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23a472869)) (.fork (leaf 0x1e61dc3a873) (leaf 0x140850))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xd1d9c244)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xea1941a825)) (.fork (leaf 0x1b22644b889) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x106e06262)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x104a07) (leaf 0x1478de))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12a8a4)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xb1d5c2b6)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11de34270)) (leaf 0x2023846e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 0 4 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 31 3 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1d21a433849) (leaf 0x13a844))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb7d68236)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x14622c41803) (leaf 0x1498e2))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xf1ddc256)) (leaf 0x1181c7)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xf61cc31853) (leaf 0x13d673282))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x124818)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xee1cc1b833)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x10aa13) (leaf 0x10ae0e41a)) (leaf 0x1be35c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de3a473867)) (.fork (leaf 0xe21bc35867) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc7d8830e)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16626c49883) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x101153) (leaf 0xffdf825e)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x2023c4778e9)) (.fork (leaf 0xfe1dc39867) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe3dc024e)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1de3ac578ab)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x115623444)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 18 6 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 28 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xc0d7a2f2)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x85)) (.fork (leaf 0x19626c45883) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12e82c)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xf21d439835) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xdd5b3364)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023c440871)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x110619430)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1021c437851) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x122814)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x105603262)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23d46a8b5)) (.fork (leaf 0xfe1ec3983b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xea5cd252)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1de3ac738e3)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11be3026e)) (leaf 0x1be35c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 30 6 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e63ac71863)) (.fork (leaf 0x1d61bc35863) (leaf 0x126e46274))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xbcd722e2)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x10ea1b)) (.fork (leaf 0x15226444809) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xf5de4258)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x12589a)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0xa213c2684b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xce19431843) (leaf 0x10de14266)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xde1ac2782f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xcbd9031e)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x19222424809)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x102dfe260)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x10c177) (leaf 0x14c691520))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xe6dc6250)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee39c6b8c7)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x118629450)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 23 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 15 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 29 6 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1da1b43584d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xc4581300)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x6a054)) (.fork (leaf 0x1a224447889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc214426811) (leaf 0xfcdf225c)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de3ac7386f)) (.fork (leaf 0xf21d432835) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe0dba24c)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1171a7) (leaf 0x2bd))) (.fork (.fork (leaf 0xda19431825) (leaf 0x11361f26a)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1e61d439863) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x123816)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x620bc1682b)) (.fork (leaf 0x1b22e44c889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x108e0a264)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xee5d5254)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x11a804)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x11fe38270)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 25 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d6394718c3)) (.fork (leaf 0xe21a433829) (leaf 0x12163b272))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xb5563234)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1021fc2f83f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x12b826)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1d638c6586b)) (.fork (leaf 0xf61dc39863) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xd4da2246)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1622b41882d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x109e0c264)) (leaf 0x1be3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xe21b42682d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x11f88e)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2102202402803004)) (.fork (leaf 0x12e25449883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xfe5f525e)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de3ac678af)) (.fork (leaf 0xfa1d432835) (leaf 0x144858))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe25bd24e)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x17e2dc578a7)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x11462126a)) (leaf 0x1be36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 1 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 28 5 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ea39471865)) (.fork (leaf 0x1d61bc3584b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x11d80a)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x2023f46e8bd)) (.fork (leaf 0x11e23445883) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf75e725a)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xce12423843) (leaf 0xdbdb035e)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xea1cc2a853)) (.fork (leaf 0x1161a5) (leaf 0x1568fc))) (.fork (.fork (leaf 0xd619431843) (leaf 0x10e615428)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f23a4738e5)) (.fork (leaf 0xde19c2782f) (leaf 0x13666527e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xcd593242)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e2644b893) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1035ff3fc)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1021e42c839) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xda17426845) (leaf 0xe7dc838e)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1be36c678cb)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x13783e)) (leaf 0x1c237c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d639c71863)) (.fork (leaf 0x1d61bc3686b) (leaf 0x125643274))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xb956b236)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ee39c5b877)) (.fork (leaf 0x18624c41803) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x12c8a8)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1e61ec39853) (leaf 0x13e675282))) (.fork (.fork (leaf 0xca15422843) (leaf 0xd85a9248)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1722dc1c837)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x10c611266)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xe21bc3382f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x120890)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x14620c11803)) (.fork (leaf 0x1aa2644a893) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xb215429845) (leaf 0x130830)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ee1dc39837) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x128820)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x17e2ec5b8b3)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11762726c)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 26 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xe21b43584d) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x11e88c)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x4e01c)) (.fork (leaf 0x19a2b44888d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xc214427811) (leaf 0xfb5ef25c)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e23bc758af)) (.fork (leaf 0xfa1d439835) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd212423809) (leaf 0xdf5b724c)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x2b3))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11161b268)) (leaf 0x1c23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x10ca17) (leaf 0xd159b244)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x15a29416825)) (.fork (leaf 0x1722644b889) (leaf 0x151872))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x106605262)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x102a03) (leaf 0x14785e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12a824)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb155b2b4)) (leaf 0x17a2c45682d)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1388c0)) (leaf 0x2023846e8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 0 3 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e6394718a3)) (.fork (leaf 0x1d21e434867) (leaf 0x12363f272))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x11b806)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x12622c41803) (leaf 0x149862))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xf15db256)) (leaf 0x38c398670c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1e61dc39853) (leaf 0x1418d2))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xd65a5348)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1c62cc51883) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x10ae0e264)) (leaf 0x1ee37c6b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1da1b42682d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xc758730c)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16625c49883) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xff5f73ec)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de33c5786f)) (.fork (leaf 0xf21dc39837) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xe35bf37c)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1da3ac568ab)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x11562326a)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 18 5 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 28 7 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1d61ec3584b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xc05792f0)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x5)) (.fork (leaf 0x15626c45883) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf95eb25a)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da3945686d)) (.fork (leaf 0xf21d439865) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xdd5b324a)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xf61cc35863)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x110619268)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1021c43786d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xcf597242)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xea1541a815)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1318b2)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23d4728d5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xe9dcc252)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3cc728e3)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11b62f26e)) (leaf 0x1fe37c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1d61b43582b) (leaf 0x126645274))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xbc5712e0)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19224444809) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf55e3258)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1e61cc29833) (leaf 0x1428d4))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x12581a)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0xde19c27847)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x10d613424)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1bc3584f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xcb58f240)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x15222414809)) (.fork (leaf 0x1aa2d44a815) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1025fd3f8)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x106a0b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xba14426845) (leaf 0xe65c5388)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be35c678c7)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x11862926c)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 19 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 23 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 15 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ea39452865)) (.fork (leaf 0xda1ac2682d) (leaf 0x12de54278))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xc3d802fe)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x6704e)) (.fork (leaf 0x16224447889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xfc5f13e0)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ea1d439835) (leaf 0x145e84286))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe05b9370)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee35c5b897)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x2bb))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1358ba)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd2d9e33a)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xee19c1b827)) (.fork (leaf 0x1b22644a889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1328b4)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1021fc3d877) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xeddd4254)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xb355f2bc)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x11f637270)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(prev h 0 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d639471863)) (.fork (leaf 0xf21a433849) (leaf 0x12263d272))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb6565234)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x2022043c861) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xf05d9256)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xd5da4246)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x720dc1a833)) (.fork (leaf 0x16629451883) (leaf 0x153876))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x10a60d264)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xda1942682d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xc6d8623e)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2402803004003004)) (.fork (leaf 0x16625449883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe615429843) (leaf 0xfedf63ea)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1de39c678af)) (.fork (leaf 0xea1942a835) (leaf 0x148689288))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe2dbe37a)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1622bc568ab)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x114e2226a)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 28 6 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ca38c52865)) (.fork (leaf 0x1d61ec35863) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xbf57723a)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023fc7b8df)) (.fork (leaf 0x13623c45883) (leaf 0x14b866))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf85e925a)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14267d284))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xdc5b1360)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xda1ac32863)) (.fork (leaf 0x16e2a4538a3) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1348b8)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d239c728a9)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xce595242)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x420740c815)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x103e003fe)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3cc72875)) (.fork (leaf 0xfa1ec3986b) (leaf 0x14685c))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1298a2)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1d239c728e3)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x11a62d26e)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 4 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e639c718a3)) (.fork (leaf 0x1d61ec3686b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xba56d236)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023e47b8f5)) (.fork (leaf 0x13224444809) (leaf 0x14a864))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xf45e1258)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1e61cc31853) (leaf 0x13f677282))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd95ab248)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0xba15426845)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15587a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10ce12422)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xde1ac3384f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xca58d240)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x12222408809)) (.fork (leaf 0x1aa25449815) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x101dfc260)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14585a))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xe5dc4250)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba354668c5)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x117e2826c)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 2 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 26 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 23 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(inc h 15 3 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1da394628a5)) (.fork (leaf 0xfa1b43584d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xc357f23c)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x5602c)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xfbdf025c)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xea1cc32835) (leaf 0x145683286))) (.fork (.fork (leaf 0xb212422809) (leaf 0xdfdb824c)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de33c5788f)) (.fork (leaf 0x16e2bc53827) (leaf 0x2b7))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x111e1c268)) (leaf 0x1f23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d239464869)) (.fork (leaf 0xf61d439863) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xd1d9c336)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1422644a889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x107607262)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3545a875)) (.fork (leaf 0x1021f43d86d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xecdd2254)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xb255d2b8)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x11e635270)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 9 5 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 24 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d639c718c3)) (.fork (leaf 0x1d21a433829) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb8569236)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x18622c41803) (leaf 0x159eac292))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xf25dd256)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1e61ec39863) (leaf 0x13de74282))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x124898)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xf61cc1d833)) (.fork (leaf 0x15a2a4528a3) (leaf 0x154878))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x133836)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ee3bc73867)) (.fork (leaf 0xe21bc3584f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xc8589310)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x11620c05803)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x168eca592))) (.fork (.fork (leaf 0x103153) (leaf 0xffdf83ee)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x2023c4768e9)) (.fork (leaf 0xfe1dc39837) (leaf 0x14968b288))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe3dc037e)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1722dc5a8b3)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x13683c)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1da3a472865)) (.fork (leaf 0x1d61ac2582b) (leaf 0x13c848))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xc157b2f4)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xe214427849) (leaf 0x12e8ac)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e23bc758e7)) (.fork (leaf 0xfa1d439865) (leaf 0x143856))) (.fork (.fork (leaf 0xa212423809) (leaf 0x12689c)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023e440879)) (.fork (leaf 0x16e2bc538a3) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x110e1a268)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1021c437831) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x122894)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x4207c0e81b)) (.fork (leaf 0x10d197) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x105e04262)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xfe1ec3583b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xeadce252)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3cc738e3)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x11c63126e)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 24 4 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 30 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ea3a4728e3)) (.fork (leaf 0xf61bc3582b) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xbd5732e4)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x2023f47a8ed)) (.fork (leaf 0x19226444809) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12d82a)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14167b284))) (.fork (.fork (leaf 0x102145) (leaf 0xdb5af24a)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ca2b452825) (leaf 0x185703604))) (.fork (.fork (leaf 0xce19431823) (leaf 0x10de14426)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1de1bc3584f) (leaf 0x13f84e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x121812)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xba1340e80d)) (.fork (leaf 0x10e195) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x102dfe3fa)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1021e43b839) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xe75c738c)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba36c668cb)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x118e2a26c)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 3 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 23 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 15 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xe21b43284d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xc4d82302)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x73066)) (.fork (leaf 0x16224446889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xfcdf23e2)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xf21d42a835) (leaf 0x146685286))) (.fork (.fork (leaf 0xd216424809) (leaf 0x12781e)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1da394568a5)) (.fork (leaf 0x1622a453889) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x113e2026a)) (leaf 0x1be3746d8cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1da3ac658ab)) (.fork (leaf 0xea1cc29833) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xa611421803) (leaf 0x123896)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x152874))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x10960b264)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1021fc3d85f) (leaf 0x148860))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xee5d53a8)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xb4561234)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x139842)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 28 4 (by decide))⟩,(up h 109 [110, 111, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 1 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fa7d0c349068e3bea7cfc38b0f953e7619183291dfd3e6e6d88dc09e8b3d146054f999e8a30227cbcf45180d3e567a28c049f273d146014f3f9e7e2c727c8cf3f16353e3e79f8b189f1b3cfc58b4f8b9e7e2c52795cf2b161d3e267958b0c9f0f3cac5854f859e562c227c1cf2b160d3cbe7978af09f033cbc5774f7f9e5e2bb27becf2f15d53dee7978ae89ef33cb454b4f779e5a2a527bacf2d15253dce7968a909ee33ce453a4f339e6629927b7cf3314c53cd679a8a569e533cd452a4e8b948e3a2c7948a389edb3a2c51a4f6b92621c2a7b4c9310b753d9e49685a09ecb24c42b64f63925a15727b0c92b05393d7e49781349ebb24ac08f4f5b8f8e278c3e54f598e0a214a7abc7e50f893d5631389b70c493d4e499803f017d3d4622b845f127e3d3e2d586249e9b18ac2cc85fe9e973c142aa854e9e93038c49a4f4798421c246114f4597fe3c246004f43927209a47a0c5b50d013c96027893a9e3f01d40364f219032206c77e4f2f95ca3c1c5734f2b96062c14793c5b70b7224e4099893e9e472bcc4b98af49e632c7c5908f3782be175c49b4f3f96223c3c5894f3d9e7a2b045684f3d9e7a3cfc7968a991e762a2c79b8a7b1e6629ac7988f231e4e3cac7978f211e3e36fc6de89fa9e3f3c7c5044f219e42285a797cf2f14413cae7958a2e9e4f3c9c51f4f239e46293a798cf3114b93cfe7968f3b1e723ccc79a8aab155a2a6c54e8a97150e2a2453e8a7714ca295c79f8f291e4a28dc51c8a33144e3a345124f3f948e290406b89349e7b2abc55e4e8b9d16288c7818a249d173c945134f2d951a3c345474f3b9e723cdc53c4f399e723cec7968f291e4a29245258a43146e28e45198a271d16289279dcf3514b13ce67998a669e6f3cdc79a8f3114b53cde7998a689e6b29447858a529e67297c7828a609e633c8c7968a4c9e473c9c7918a3c9e4f3cac7938a2c9e573cbc7958a1e9e5f3cbc7988dbd1b7627e2798cf1f140d3cbe7908a149e5b3c8c7948a3a9e473c9c7918a2a9e4f3cac7938a1c9e573cac7968dbb1b7227da796cf1f14093cae7908a129e533c8c7928a289e473c9c7918a1a9e4f3c9c7948db91b6e27d2794cf1f14053c9e7908a109e4b3c8c50c8f251e4e36d46d989f09e4f3c7c4ff4f259e422832791cf231e4a36dc6da89f29e4b3c7c5004f23941e3c864978a0a9e3f24ac4fe4f1d801226cc0054f1b801226c40054f19801226bc0054f17801226b40054f15801226940054f13801226540054f11800a25740034f0f800a256c0034f0d800a25640034f0b800a255c0034f09800225540014f078002254c0014f05800225440014f038002253c0014f01926224b44a44eff925e24ac4a34efd925a24c44a24efb925624bc4a14ef9924e002a77bc92300153bd6490800a9de7247c0054ef19232002a777c91700153bb6467800a9dd723340054ee98fea002a773c7f300153b963f8800a9dc71c640034ee18e2e001a76fc715000d3b7638980069db71c440034ed98e1e001a76bc6df00053b5636e80029da71b6c0014ed18dae002a767c6d500153b36369800a9d97172c0034ec98b92001a763c5c7000d3b162e280069d87170c0034ec18b82001a75fc5bf000d3af62c580029d7716240014eb98b0e000a75bc57d000d3ad62bd80069d6715e40034eb18aee001a757c575000d3ab62b980069d5715c40034ea98a9a000a753c54b00053a962a480029d47151c0014ea18a8a000a74fc54300053a762a080069d3714fc0034e998a7a001a74bc53b000d3a5629680029d2714ac0014e918a52000a747c52700053a3629280029d17148c0014e89800e14840024e87800e147c0024e85800e14740024e83800e146c0024e81800e14640024e7f800e145c0024e7d800614540004e7b8006144c0004e79800614440004e778006143c0004e75800614340004e738006142c0004e71801214240054e6f8012141c0054e6d8a060022735c501001139a627f80089ccf13f40044e6589f60022731c4f70011398627180089cbf13840044e5d89be002272dc4710011396623780089caf11b40044e5588d60022729c395001139461c980089c9f0e440044e4d871e0022725c2bf0009392615e80049c8f0aec0024e4585720012721c2b70009390615a80049c7f0acc0024e3d8562001271dc2af000938e615680049c6f0a1c0004e35850a0002719c283000138c614080009c5f09fc0004e2d84fa0002715c279001138a613b80089c4f09d40044e2582960012711c149000938860a380049c3f05140024e1d8286001270dc1410009386609f80049c2f04f40024e1582760012709c1390009384608380009c1f04140004e0d82060002705c0a10009382604f80049c0f02740024e0581360012701c0990009380604b80049bff02540024dfd812600126fdc091000937e603580009bef01a40004df580ce00026f9c065000137c603180009bdf017c0024ded80ba00126f5c05b000937a602c80049bcf015c0024de580aa00126f1c0530009378601580009bbf00a40004ddd804e00026edc025000137660028023000d375e0028021000d3756002801f000d374e002801d000d3746002801b000d373e0028019000d373600080170005372e00080150005372600080130005371e000801100053716000800f0005370e000800d0005) (ReplayFast.packedGroup 6 0x24e4109820ca26f11740aa8430a26b176c2f08efca26709a449a513183c2077c77d504da09a2502897c5b50c3944b60ae8248a2573ddc0f85129926e3ddc0c4512786e61e8c49e4e8b863624ea796c5ef0be23bf279dc3ed127d3ce6781852e9e7b17ac2f28efc9eef04742cf89369ef324e42d6868f0d053cbe44e880721cd3cae63a833718ed3cfe3ea87d91e473fdc85a5123a2463c8c79f8f2b1f022c047978f791eee3cf479c8f3b1e5a2b845718aaf1d162a6c5698a6d016e24ca745ca7515123a2c54d8ad314fa032c49a4e8b952e2a1454a8aa915722b045664f779eee2a945578ab69ef32abc7bc8ab9159e3cf45714f239e622caa891cb3f167a448c5968f23165d448e7c08afd1f123e4479acf3116513e067c08f351e662b3c8918f7915753cd656f8f3315822b22799d123155e2ada892cf751541448e7ba8f77154d3dd67ba9123224a3ccc79a91211d1544967a38a72a24744145415121926a290484b8a42a23f2fc47898bf2a23b30bc7888c30a23730f439d8c3ea23333d43f48cf2a22f445c6aa88ab1aad445e49b8d550896355a88acd8121b635fa7b8cda11e36368a889cda91e3a36aa7bccf7715523de48828f3b150d3dde7bb91131e8e3dc2889d10515093d1e5368933010229ba888d111184630847a382ab127d444649d8c210e0e308a887c2051271443677e872d0f89442e49c85b50d961a1a884cba5046a2e9a883c9412052234a882ca7d1ffa29fa881cc6f1906321463a8c7718d2268462f500b927216d4365900aa2032504472865711b143fe86b8940a1fb1bbc3bf50fb8b56188a87cc88f13ca222287bc71f113a223287acd39080a34ea74ec6211d7e3a7478050f39086276442250f1837a252a75fc61d1d7e1882877c34506763bfa876c939025242c27b4c61d0c423c9c75f8f689ebf24e410582051c2e3d7a875c8d3128143a61078938a1cf22244e68890a1cb128c4a050e392763e7477f8045200d43864a08901101a234a86fc803100a3bf286ec5fb126d436e47384bb128143660e081c31df5435e47187f911b5435621984371295434e3828796a1a325ac0f850cf926e04540d1818ca19b085408a81f2a1973ed477f80390191432625f821903dd431e0978204a18b070c0364ef78e5e1cd477e4ecf87f60ff477f4ee99dd23b3c77b894ca18702b40578efaa1830eec1dc8efaa17f24ec18d831f12c624d285ec93d0de21f5447190b2a1773c447308e5f058142e649e877b13b21df285bc93f1c2e38941f750b59f3a0bca859c7771279404e3cb90130f1d42c610a820ca15f08141058e17215b085c77f50ab80fe02fa854cd3910d234ea853c7b90f7a3c02852c93d1e02154c7e1877ca147201c44350a18c76253284fc265213b05447ee509b8bea061a84cc3f312f20fb284bc0510a7224ea84ac9390936122c102509399321dcc64d50918c9a192c4a6508f8cca198c846c7231df9422e39187c6a1131ec43d58f00a10f21ac436894ca10b20444078efca1070c6449d508196b22dba83fcba504362e9a83ec0e7126941ee3bf893ca01f0e8480750798f2e26ec3ca50778bb241d62ca858c9ea311747a850739ad23c5c6b5507193160922837c93504c203a2809ceaf202541b61d084a6a0d71c743e65069926a419e13580e8a0cb03a449a50639e021bac3bf5061926a25b4071505f8baa22327fecffd1269417664b8caaa0b733fc78a8d00a0b3230c449504f9b16413a82bc93504ca038a82ac9a30949414e3448938a0a30e8424f5035a06a3652827d0351b2541061cd9040a09b129c4c4849ca097216449f50498bbe223a823c93b08ae0c6a822c4b9038a128a821c6590b1941064a084d1201d40b6487902ca07f18b4312503d8baa230c445503b8c5a18c44a650399a720ffc69d50378f5a253281acd8f1e323642819c5b510a540c6337866d1df940be7ea88d2a05b16d433f502b9d6e3c02814c66b0cd23bf2813c5df111d40960eb8246a0471754449502192721a244ea8680a03f18744e3861ea03b1d8c3b2894ca0371c2449f5019926e17e44e385f6a02f23e447f894ca02b1bf43aa500f9282071480750139dc63c02808c6f111c620fa7e2cfc51279403e25b84a4a01b1f943e7500b9272199c481867ea013228c2ea88c30e3e222a803c93b2006266c18c50058e4e222a801c31d1275400633389409fff3c642724ffd811615ac49c4ffb84ca09427fcc4a112813fde16382c31df53fd649d8f011fa61be43ad4ff38106156c49e4fc185963f027f8c939120a19fa7f7c13107d13fb64a0865f1fd723a446a4fe9926601cc0614fe78c8a192c7e14fe5839609327f1cf070b26176c2c64fe1837e09427efc7010f1d3f76128898f04953f6e3ca89dd0f253f6636086c312993f5e499807f01853f5640a88171df93f4e3b387611e013f4648089409f9f0eac7e6c4d109393f2e3f087e712993f26269891512713f0e3ce8fc29f8f1f5c3e8894c9f8b3b743bd8fc38f423c027e0c2c91df53efe49c84d11f7b02241024fbb8b62205c2c64fb99f4624f27dbc55b1266031c7dac0eb01da3bfa7d9c9910cf13ec647b88e909493ebe377886510813eb649c820f12f6082a7d5c089120a24e27d4cf270cfa022426b82049f4f1d6449d4edd927a1ddc76e877a9f4b24cc1be8075017d3e8e499837d0106)) (q (ReplayFast.packedGroup 6 0x4a448918b509f1b3e3459b5291a5223cd47c88f891efe3e0457f52919f1a2cea947cf8d16713e6e6cd8f9aa06b363481a51159afa4452946cd7b222945ce6bc9172a51735dc8b950739aa641ca944cd5120e544866a79120a23335348904f6d9a963db2794ccf11e513dbe6778f6ea0b733b482d911919f1416e82d8d04a50f32c4942cc9d25073234940cc7924ff318c93ed11b18993df660e8f7ca4f7307c7be4f8598363e127c3cc191f0d444660b8f86a23b304c7c7511b9f26446c88e8c112222309288ed11d1865446e88d8c409e8b2f7c7a2527997c23d127cccbdd1f3149de5ed8f989f2f2f647cb515597ae3e5a88fcbd31f293e4e93a8f93223e2f448aa8be6a23f447c5fa5275977a49ce5d49271972649be5be926d96da49ae5ab8f7b96863e0e7988b309f172b648824f31a22e3cc47c58f8315ee2b5c7bd4f319e622c8a88bcac31ee32a7c5584f7394663dca889ca311ee53e6e7cd91131ee2369a889d1131b5d3e6e7cd91171ee2369288bd1131b5941ce8398d67222e3572839d0731ae144868908d65222e356a890d0731add3db67b68d63222e35627b6d0731ad93ca6794911919f93ca682d8d089edf3dbc88c8cfa9edf416c6834f479e8e446467b4f47a0b6340a7becf7d1e8e44446164f47a23a30ea7bed11b18913e167c28f7d222230aa7bed11d18713e1688d8c469f0f3e1c7c2911118513e1688e8c369f0f446c6224f8f9f1e3e1c8888c269f0f447461a4f8fa236310a7a2cf451f1e45545f74f8fa23e2ff27cccf991f1e45545f64f8fa23e2fea7cbcf971f1e45545f54f8fa23e2fe27cacf951f1e45545f44f8fa23e2fda7c6cf8d1f1e3dfc57d8f869f1b3cc45935105a20a3e347c28f7d15f144167988b249ee73dcc8828f471ede3ca47b69120a4d300fc499526787621ffc49f52659016165c32f91bca4c733a4673926319ce0dfc67452638fb224f2930c93507161fb449d525f926600f406080bf05de259c877525d82ea05dc71090b4a1431e7c3cd90a11f85496e26884d321a624fa857d0af1271431678280892189496678381650256042292bc11b03e14956784872d0dfe1b82929c15d049149461be893d070a1dea927cf050aa6153a926cf050aae153a925c93d0f6643f287dc62b21f54926782807300d9491e87c888f08ca24ea922cf07073e044408452439e0a0294044806ca48324dc44f859f0bfd434610a811521a24332836c941096a41b283acf0720e9435e86b8940a16324e409290b0a47f3c24148839d051148f67838163025a042291dc901127e24144838fef12713d367a68936a47324e41f183e504093d0e1308f42a46f44cc13752359282239440488d49f773c1c7dd4fcf9f9e250278bc4511e2e10041978472a467160432d8f4aa46309244bf824ca45f062c49b522d9282129c4c784a0a0c3418483e522b9e1a028a914c4a51281489e24e8940a44b129c4a0522387d224fa910c6871271487e3418938a43b1a1449c521b8d0224e290ccf130db1485e3008936a42b0d9449e52139e121b82908c855127d483e42e893ea41b215c49f520b9e32246a904cf110e35481e429893ea40b216c49f52038eaa24ea900cf1b09f147fe0618932a3fb3c342bf51fb8efa24f28fcc77912793d967fe8f64a3ef3ff4497808ca3eb3c2414451f38ef624f28f8c75d127547be3ab893aa3db3c1c08451eb86c624f28f4c3671279479e1b4893c9e2b3c541cb51e59e1e17328f1cf0500d9478605e8932a3bf031c49951dd817e24ca8edc0c1126547660628932a3af3c0c01651d59e220b028e9c3eb127d47461f9893ea39f0fc449f51cd87de24fa8e5cf0f0299472678b8472a38f063c49b51c5831624da8e1cf0b00c147060c38936a37f063449b51bd9e0e16328ddc209127146e61058938a36f081c49c51b59e2609ea8d9c20d127146c618b893aa35f17f449b51ad8bee24da8d5c5ff126d46a62fc8936a34f3c6c49251a5863e24ea8d1c3151275468678e8928a33f234c4a0519d91b625028cdc8d71281466646a8940a32f038449a519581be24d28c9c49f12814646782854ea24b3c7428251718802101c4a54f33926e175445185fc9eff3dfc7998add15aa2b4c49980f312693cce7998abf22e224cc5578ab3224a2a6c0558a9ca31f06fc8c6c26104a5422666190891989462e0c48936a3130b341678efaa30f2504481866721d546163e289df0f95460e5a9863316a9460678e84ef0a0945fe0728934a2fb3c0c39085370a5d3d3e3158f4ea2f71ed43dd894ca2f337b477f5177917645d644789e1110d44868908a449e673ccc5645115a22a36128b9d1151b0545c67998aca9e8f3d1c5385105a20a2a028b7c8af111d37be01d8def05e545b649e86f10fbe1dda8b3cd5f1ac2459c232893ea2d707bc4ba81f2a2d31184228894aa2cf357c45e8d60a2cb31d41958c76a2c72e9434a8ba6a2c3330c3d18cc4a2bf2e9434c8ba6a2bb022449a515b85e2390417951598c8206ec78091579e223bfa8aacbe522662f8a8a9cbb3176a2e945d38b9913262e428a8cc750ed231da8a7c67f1271453649980bf12de02f28a5c907120224fc15383f2a2930be44af82f4a28f227c87c5145825e1b2c49c51439f8e1f2a8a0c8c31dee221a89fc79f0f3625327e6cfcd128144f62ad913b9266031c4af80c2a273) (q (ReplayFast.packedGroup 6 0x13049004f81955e3e029efd113007e3dca9eecc7f27b7314c63453d996a619245aa53d79a7221e469d53d5a3fe37a48ee53d396a606a45aa5375a6ea24ea9afc93b0ece4d7a9e8ce9b1e014f3e2d592051d9218929e6d39d09a2466a9e5c93f1e76266c8e753c99a3634b29e3c69f1e014f1603c8ecea7874dec8d753c19f223dfa74bd12f0b6a3a5a9dfcb530c822d529decb7b17053b1e49c85a90c4a3b1c82953bb927216a49108ec70c494ee67568f00a76f046c0f553b581da24d29d9cba50d3e2e9a853ccc3214e33129d8ceaf1d5647ca9d7ceb71d6647ca9d6c0fd1dfd3b0690e8ec1229d4eae4518888a75341ec75a90b2a74f2004378889d26a14e960e981d51df54e8e0e381c91df53e9e49d91ef13b63e9a9d0c15104954e7e5a9863916a94e7648084d7127d4db61fc936ca7371e5c757878ea7333ed48ed53978b1e46f29cac5b5117644bc74bce970c494e263469388a727155477e4ff39fe647729c8cad515a603ec0808efea71f46f477e538ba71624d29c6c1ad23914e2e1329194a7131a4c4a653879976333a9c2c06f23c53a767418e7f1d323a729c1cc0d268a303a9c0cf051df54dfe15491f4a6c324dc9bd93609dc324ec37c87971dc247c29a9d3531f861e4a812c26120494d4e4dd856726a53a6e8d48e9b23554df689a8888a6bf4d7c49d4f339e664dee4de90dca6f322ec89753779a3e34c46a053758e0a22e48f85373a24e3bfa9b8d2bd223240d49458f91209e3dfa9b7c8c123414db61fb894aa6d71a4478053699e4e488a9b3c8a30baa22ec44553658b9e174c77e536397062e629b0d1af1e6e3f729afd35d13b624ec29a88c31f4d4d7649d8535118647ba9adc55523214d667718794a6af15643c053558d22159c90e53539f863c0437c8796a6a320fc7628846a69f24e42d4868f24413b2e7658ec32441418e49e8fc51f861564831534d9f863c0437591faa69725040e593498972464a9a3c5ed049145b649e88f522d94d16379829b12794d0e21d803d05e14d068dd897723714cfe35d933d8ba21ad299dc93722b64bdc8e2501d9fa61a6c80e5339918e44ba99bc9370876046c99b816123154cde49b843b02360a44999918aa66b179c2f18efca667056477d53318dc61bd4909532f916a18c4310532d84be094a995c5dd0bb23bf2994c5311e714c9e1cf839d1df54c9640e8941076e204c49f5323821e04b48f65321821e053c8f6531f8bd2230c443531d85e6266417b531b927a155447a9316a633176483a5317927a1bc496d4edf908a3b7c41f53158ff61ff477e53138dce484a988c6bb0bbe1ad2983c7fb260d4c3e43288671e01499e93383ab11ca4662986c937034a00ec917530b8972436c8cc53098bbe227c44953078dd24952855d0ab12654c1614791f4a607250425c81d121c941168228940a60307740ed8efaa5ff24cc03991dca5fb0a4c8fa52fb876a0ecc77d52f9a38225f48c552f78346069477f52f580fe4852979c299088e0bc2978c7430e8e20fa977c25f02a2094a84cd099127d451e2ef9146a5db24dc087918aa5d72504471880123314ba649b915b05e6462c6f6810b1dfd4b9e019816d23ad4b96404880b1df9407680e86971fa54b8e40492e18dfa484a96fc7390f894b763ec837f12793b5e3ec87d5126610ec01e82f29dab3b5476b9206a5b724f43ea90b2a5b324cc8ef896923b5447e09792229f2f3e4c94c8bb1258e3d145e18f97223a4a7c5ce911f18aa4b249528bb31f0e3204965905d178e324c65292771f0a315c6368c83192a329c9558cbd255e333c9588cdf256a3dbc95e8d13206a347c7c48d311f363504827911925154b5e03d91fea5ab346469752d39a3234aa7a3cd0f19d63d1a968ccc719b14b3e64f8cb8a59b327c65952cb98f6323a964cc4f18c93e1e6278c6aa23f447c7c3511da23e4472963cbab177d49b65d58bc4a4eb49ac5ca4f9396fe2e527c7cb7f17353dee7bd8b6e9e633cc45a54f9596662d2a93ecf3116894a0e5998b44a50f4a149438cc8a50b4a049428cb4a5034a049418ca0a50349fc9408c90a4ff446c93f8c7ca237446c93e8c66a237446c7ca8f8f1f26305288dd11b18a13e569398f9524ea2f52939d27124e62f02938d26f24e22eb2937d26b24de2e5a935d26b24da2e02935cf7b24d62dc27bdcf831ef62d6a7c1cf311f062d1a78fcf051b923e8478f4f319f163cc459a52c59b8a370c781804b1fee00b28acc63903664562821c5e30ffa3c1c2d88597208541de783880b0cda41da78dc6c31e361f7445688f312494b0e36885bca5831fbc2b052bf923a157a946c273024144561c6808e9ee3136c09b511789ea08e2882c4f3053d3e067c08ac5220a445c56d4f8b9f023e2c7b88ac6a5134a2488a5073a0e64a3295ed28925194aee69b8d46a57334d46a352b79a6e351295acd351a894ace68a8d24a563345469152af99c63ca2956ccbf19a94aae6608cd2a55332fc66952a7992e32b2952cc71190d4a8e6398c86a54331cc644529f9efa316a93dd27b18b53d165e58f44a53b2f347a25279979a49e294dcba3176d4a665d08bb6a52f2e8c5dc529596ee2e2a949cb791719448e8918b669eeb448c5b24f819f023dd45514f81953e2ad27cdcd991f353dfe6cb8f9a9f1336646ce4f919b2e3672948d291169d3cd69488b4ca247) (ReplayFast.packedGroup 6 0x5256a4a901aa0570bd44cb82f29d833b0490e902b0f2152ee7ea94baaa671e8c7ff5531886a42d2a97c1b50372252aa96c0a5014e3beaa95c379129554a696e8defa2b637bc77f5527a916347aa92c93702b253f2a91c6bd114e469a845d08b0f8e1ca4818552180fe42f286ac43321aa527c1bc83871e29547e4cb91e6aa3b04bc9e5551b927e11649115519927e11648e75517881a21a449f55158b06160477e52db80fe53fc96d5513a32a25bc8cb55119ffa1e3aa87cf77107954363f2878eaa17199ca84c90511b9541e96e87c6a89b4984a268934aa0b24fc90789c52419540e0229060aa033e7417a54ff810224caa7ec937087653caa7dd4171e163bfaa7cc65d11d22372a7bc841137e211aa7ac66712062372a79c03d231542d616290b4a9e3043410a81f0a9df011483e54ed8072476aa75c11303d553a67858f00a9cf387c79d54e5927a1ba4471907aa9c7390c7239148a9c31c04909510d9eae1f94399910ca9af2024a6b54d58e025352a6fc939236625b48dd54dd809e24d2a6dc10f03d553661be9342a9af1c8c98954d58e06488aa53c03906fa529aa69c335129553363e292df2999534645d93fea99f1ce4a66c73720614ffe39393fea99700e417950d38fca434aa64c7010e064742a63c0391dfd53163919212a98716149da91dea98303bc8da54bf8ba246aaa5ec7f92977240446e53b5a76a24caa5cc6bb238952de08b83fd07a552d67a48dfd232952ce0558934a963317c49d8c7f1902454462592c8a95f00f422182f0a95b25049ce919aa957477470091daa9532d4c5aa81b303763bfaa53c299086a0bc2a52d18b1c36471270ec1eb1c3a07baa51c29505f1528679385b51e75527e07780f112955276086812323d9526e49b859d113e46a2828c941096a4142a4cc4f123314c0e49b811b006a056c8c5502f9282240c81754979282525c1dd93032181525e4a084b9245248940e78fa0a6073e8498154958e0e0aac49d4f8b9f023e2ca078abe9e8f44cc36591b2a55f0bbc4cf82f6a6e312e490a4f7ba5ba49843e7527d9e1e3c029efd269168224cc9ef8aaf24fa4204a0f8f7aa2cf459c9b85289a2ce4a22931d263255d444e88992631e8d3db68b38f6ca0b7498c82d528fa4d24a3a88ed383223944469c19110a4e349a47b9927117893e169c18f84a53f4e0c94f4f35a4d23cd27c6d2691f193cc67b992691e614a469349290a5033dcc9c19269250232ca88dd26927063dcc88d5275a4d23dcc93a526fa4d23dcc93752859ee64e0c9349284a4ff3dcc934938324fe323aa49cf7324d249f2939d2691ee649caa48cf7324d249c45df548fa4d23dcc7bd4f83a4d23dcc7c14f8ba4d23dcc7c54f81a4d23dcc7c04f97a2264e0c8b392631f2d49ae9348f7324d62e6a94acf7525294a4e7ba9292a57b459c95e5073a2ce41ca890d167224144668b39118a567444c95952b1a2264ac27b7d2631edd3ca69318ce51e5152368898d10a917444c6895489926603b401b91dea90f04bc8f6548584c23f82a41c16302ce3beaa40c93f28ff04c48d9547d82de05c477d51418bda4502a3dd07f176551e644a889b12993a4635286a31e013b5633186650d9624fc2da8ed51dfa4cd4748912ea8ef513c78a894aa8eb47e44eb91f2a8e7390c77f5471926e485c4df90dca8df00cc8ee546d80664c72a35d1330d9624e40e28faca4f72e941198ba6a4f30ca401c82f69f334e0c931911322ce24e45c8907f1f262ebc9368bc91f3249e47c2927b18ae4a94636905d19064aa464a92af194e4ac465d92b5199e4af466f90351ede50b4689904f1a3e4a2c6988d412231491e923888f28d322ec49f5467927a01fc26391eaa8cb25043338905233d518e2b38790a8c3055c124545f9eee16740f9545d84be093aa2dcd411a8642a46948d2ca8b334e4a0b8d3aa8af0984054824ca8ab3dcc9348f8323064202a29c801233951460ae8250a89f0c94193894aa89b24ec10b821521c6512e7ce82a52349512603f80812165511e39494458faa1f1aa21c079042e07caa20c933007a0df485553e7898e4f9aa1fc6570cba24e40ec825f04a150f649d9165190550ee81a928b209e50b2a1cc4b7039607c2a1bd21b139e453aa1ac869081e24faa19c89d1121448e03f8932a857238ca18c6e9107d3dd69348f7528622d04a17942b224550c679a9122a85f4f4c59651139a164c94686526995e63ddc57a5167a2ce24ec4618d609ee73dcc9349112a85b367c7cd542b9f1a4a429a6d34d12794e860548265274150a66fe8dfb23fd509e054815b281150960ae942388ae10c2a10c933015e00c48ee541fa3062cbaa0ec4572445506e08d918aa8330d741ab91dca82f21e443b8f00a82b0ddc1c0894aa82702a484f54119206203446e540f95aa03cc56953f5a7ea4812746cea11d1a3bf2a06c0b10f8d3cce49b862f0baa3ccaa05cefd210a16cc7f15355a6aa24e2a04c04b2805501e40088dca80b230c90154038062475a9accedb26b1500622c8430a7ff228c81153fd926e22a42ce9018a7f70a4c9fcc2a723e94fde01a91d6a7eb3b6c90353f382ba092a9f8c62b0b52189a9f7c62b0b523d529f6c3311dfd4fae49b862b0b323d344da9216a7d318ac7804ee18f1e3b843cb8eaf1e014f9e03f93b6a7cb34b469e53e3974a1a745d353e1888a)))) (q (q (ReplayFast.packedGroup 6 0x40a4a035047a08e03748d25671926603acacb566f870654aab36c34711c624f2b35c5b3237959a63939444accf24d449980a9268d5996a599346acb3596449f56638e624032b30c8e3280d597eafc8413111d597649d87c524c2468cafc846308ba24fc4068886acb71cc47ab565988c63fbab2bc21700f256c2b2ac44b113e24da948c94110024a5a959d2b32522594c5a45291a5222d82b29cb5316aa26145a05651a5ca4e3ab27c59d0de2593641e89e7107d3aee7548ebb1df9592e0e083af290d592603f81eb130e07a2b23c8012615591615191f4a93724dc35d949a9fdf24fc2688feeac871c9c3fb964191762274449534992823e849a4540982c25022b1fc93306fa00f48a6563daa5a3c7a807d00f128158ee400903111b958e66e48dc5127e4bec268812f1e7558de77f90ad00fa58d6ac78e052b3248aab19c8911396221ab18c80126f958be5ae91832c5558b665d8d31199e5754a93562b965e3e5449b8b5d16be4f4c5a09282a0e341c412551f3927a1f648f956298d9e1fac48591a0ac4f1b94909501b9e1239ec89893a51282406c49c5625a9661f12b11cf3d0c394cb60df932cac435644b0fd161199558764619022ac37430c12450378f4a40dab0cc9370c56166c8d5561783e2557c7108f9ca12f425c49a5615927e16d445d9206ac2701fc0f556119f863c0437d8796ac1f2e941178ba6ac1b1314900560b8e6e1ce481456099176408ab03c24912e2093a94bc8e322214df644f937ca5374a6c94b8ba5174e2e745c88993171d48b6ad484b524595816472883eac071ce444456018396094aaffc1d728ad44464a0919913aa4672a45c1132479562e393958aa89b1f94a265263a4c6522a794cf2929154ac679492b0a2ab45548884f359e6a2d82959d29116c5522ea4592b29efb522c690505ba0b6331c66e4f859f0a4e0c7be8c5cabfb3e1462c548d9f0a315a82dd05b29193dbe6708f6eabf357e445d893eabf7245426b8938abf31194465893aab97437cae555c59b965712abdce7b2af557de73b8e730e72559a9e7d3cf127d56ee73d95ba9eb33d6449f52f5927a131c97a54ad89a252b2a40c905127224049ce9480a8a7514c4a05409814e50229fdc39d27f54d1e2f49346a647053c99152e785964b9a78fcdc31e3d502e73e940aaa930eccaa4527d8ed643bc3b6927ca2fb14c48be55379a7234ec87a9536a8eb51d449e53e186f64f82afac6590b2617648de4f63a9fe3d8a7b0d3451ec13e569478f94a5af4b5c49955f38e4e57a4ac555f19e0e3beaad3c6552b4d56deadb8938abdf44cc1309437a86e24e2af6c6610cbe57ae39c87371df9465e480919ca0fb24d483e8971232d57a6222843f1295579e474919aabcb24148cd55e3875a57861d78efaabbf19748cc55dd8166478aaedc9412182464aaecd0c123e9575e4718940abab337c7b755d39dee24eaae8c4d723393fb64a0881b1fd9573e02691d6ab9b112490055cb9dfa3cf42d786532b7d4766499803323b157264a087391e42467aae3c0a91265571697d93f8a5fb4bf477d55c39002238c8ce55c1920a1e4aadfc597237956f69fa8f00ab7739dc380957aab7318bc31155b784c23eb2adac8f3234d56ce37d93951e014e5e2d29396ab63072c0f755af91d256b632b9508ab57502c77e55a9874e0ea477d55a78aaa552aa05ce791cea194ca0555a5816602d477d54b3a96624caad1d0df21cd568693192b0aaff42a449f5579aaf255fc4a5559f9f06523c84093d31681567621d944f20555616ac291611279560668b9580ab37124423c958f2b2e24d40548932ab03329465e8ccf19be56028bfc93522fe258c83255999bf637fc0f75597926601e489d55958fee22e4984559399965646a468cdb20b556067b7948b1a3e50b4a46905b2b02336a82bc935009e415a9a0d341127138167028e0b03dd563e7008e0703dd56366eb8dcf1272098485753e98c5e4fa2ac5c73b0e620be4a27893aab1319943318efcab0f3b24780558599860dd4662545b9bae37549c88932a85b345c68d8d3325764af481a942d209e4a2ca2d9118ab0723bc8d35581999632bc65b557f98ea0d0c63b557d8fae44faabdd0df0dd2484aabccc77067e31d2abbcc75134231da968d2d122254236394908caaeb160c2c09084a37f17bc4088886a38f24dc8e38961237d55ce49c85670d3e55c690e89c3243d55be49f83fd02524f2aab6cefd0e6e1f12ab5c93504c245fa7acc8b91eb155a60ab815b1df5559e45d95659e7a221aab1c59d113e20faab0ce471dfd557e0f58e0303e1557649c8b8f22c6556e5cc8bae9f1724cc5578f8aa6ef4a7c5e392a524ee41747c292a918ae498c63692b119064ad464a92bd194e40d465d942d199e413c66f928b1ede4464a459376aab3440ca1e50ad842a42b286ad44f21a9555e499803d23c155569118e3f239d554e31585a90c49554645988c1227d40b68168938aa9f24e42b4866b1fe1553639b87c6aa9715a48c8515f974a2e9c8af86a1129955261a3828f05864fe2aa3c1711b860b2c0199538aa8b00cc178554381de03c48b88fb4a2a72ed48a98b8f173155069879204aa7f240486b553da4c24612a9dc28f05f554e677d90c323ad4f8e9f193b31e0154de205894aa2fb174c8be5535821e064280dc657205d3a465d28e91174d) (q (ReplayFast.packedGroup 6 0x4f2ab9ec695044a24e2b9dc233045e3bfab9ccb69039a2daaa3dc93917222e74a3d57379d4647e2ae9ce75127614dcae95735a15a45aab99cdeb1dfd5b8e6968ccb2dc55cc601d832920555cbe01d90b4ae5b549c698572b8e5a1ccc77e57299d0e3a0c987554586fa551282fc8a320bd5c9e2f49176ae4b2194423571b86fa5c6a999c16126655c5e8689716ae4717544475721a58e4472a98ceff007254c2b8fc2612b4a0932b8ec29905f15c6e01c82faae334b349685717a15a3bfc03e81f2ae2b2e941118ba6ae2724cc03d837d23fd5416130815d015213c41294ed99db23b8ca82571184c202a4a28570fae0a24d4560940f1f053e9e9098efcaba7574c7d3570d9276117416291a2ae17044c92c5709a15a43a2b83cf8b2e0b2a6ca598a9cae072e145cc96b2ae0331fc8aa93daadff523463656fd8e4a1cac77e52bf9ec64afc2b756fb8cb2196c77e56f99f3a08a4a2756f7927a1f5483d56f582d24cb2b79d4ff00fe47e2b78c8bb0fee223291ed2fb24795bbe2f791bca097412c4ee9204addb3ddc08d883eadd73acc85c512d839644b26f4cde91bda0bd26f2c937006e37948e056cf926603b4b6756e998ea43bc63b51039906440c63a8c772d6a314c3b58e912dcf45545d78bc2a4fb31d493e8c76adcb126c2498248adc7564468d56dbadb6467ab70c93323b6477c96e9448a48b04bc9225155979e455288ecbcf223949de5e79276a53b2f3c94e4f45979e3d1288dcbcf223549fe5e7927e9f2f2f3c7cb56df926652949cc56dd927a23a485956db93a24672b6cd0db23395b5e1be893cadab349c49f8f7d1a624aec8b390a91a815b4e0e59606ada312c490056cf926600dc96c556591865592847c729211d4dde5e78b8925362e747a293bd26ed5b36afd88dcaab331bcaac4feb9fd62502b65c935009e4e2ab64c8052b7d5b1e5d291091c56252a9decbb322a6458c9de56c5900a451ab61c4c703d55b0686d88e503d55afea8b94351dfd5af696e87c6ab7314d4adc56bb921e15a43c74ec792723b1c4dd93baad7324e436595891dfa16bc82956b796a6193c5aa56b598ea1db463b56b3a0fe2ebaa7dd43529f5561e74d958723555ac63d08eab0f295abe2599200ad5b1ccc29b9202ad5724fc90389e724215aa63ea871d0f9d5a9e69383d91a515a963d08eab0f254fb68548d3c9e5731d463b8f2b27d95a8e47194bcad435a348d7569fa42e5a764da91aaad3702a4a2b824d127244cc2da8624ad333a0c743934ca0d71f5483556978d721afc4a656958a6a18bc3105693acce44aab48d2dd0faa4d0ab47ce751ce6160c886568d8c5a18c47e5568b9e223c02a7dd51729f55a26ac79596ad0f01e406456858b06511ab41c93904c246e470b910e9c3338648e8568188ae0fd2b08cfc32c22159c7ed567f815224d2b39d30f0df6483aa0ed41d127d59b673a8e790b9e16542d79650ac83202c83a558d810e5632a8dc93f0262546a835c7e520d5599e10c8213129538d67848e351c5e0d1c49e96672c8259b424989390e623d5ca599673126959b63988f57126640343ea92dd2a2a206c461931f26864c2449b5641ac8224d2a7acf0f1f395906b20893329ea240440696671272124c1a3893d1e1238dca8a866d11c62372b3ec08722fd5906a7a88bb1266590440696671272124c7178e351c6e59f439c95f70f8e4b749a19309126d59f62499667127224cc71b94f5120220341a3893d1e1240c447188dc9c6f02a4b395641a9ea1c9c1a3893d288a52cc406849b09264d1cb2054f5926a24cc054849b0916599c49f967729ea38dc71989391276124c7178e35268e2004b3e966d1f3a021cac6566d927e24ec82383d72a0259b4b2a895f05f159f671b8e33127e38bc71a91d12796115c09492472caa227c49b803d05ea59c47ce54e7927e04a4a73567b8bda581ab3cc565249d59de49c82150252537aa80c457248d411e49d91a512c63a2ab18d0e325ba3e7aa7ad6671272124c1a3893d1e121c9c3ea94450f9e52ccb398583127a238cb1d86f10f0a41eab39c2611fc9597644b88b31125599632f86611df959b649f89391e76488ca6f8457248e389472f965505ea0bc41928f9d0706087c8b45667acce24cc0548934accf126c24996672cda2414b32960b280d5996b32965b127638cc71a89352cba124c8f796650f8a4984b2d966d0936124c7198e352ce6425c8d195f929ea57e449d84571002221aa7ac93f101a221ca7a8425049159ce1a3893d2cca596c71a8e2f2cd21f1c96e89350f8a4984b368905092638cc7849379127e59cc4998905007e3ce48149406ace759cc7f28667280d57062cc868f0c564792b3ac93b08c6013c8d1565d809e59728f7d1330d963f92b39c93b05e2476cb2a80d3234657e422b888aaccb59b4482849b09260d1c49e8f0929665994b3987390b063a3c9188fe5226647bcb3a900d0fae1f94b3294b3120a39cc2c18e8f24623f9489988c326de3afc310962326a618fc85095c10cf6501ab3ad4b31e12124c24d96652cea19ac46890290cce582c74792311fca44cc9bc8933127e24d42458e2f1c6638d471b8f092ce258c422b922323a238647ce9046ac63580c4439631113a5954afc89372446474401e8e192a0159d6482966d280d47be49d87e5118647bc75f8e9d26a559ce78489052cda) (ReplayFast.packedGroup 6 0x3bfc7ce91d4afc742045c28b98afc301c48f157df80760ca417a57ddaa4e34c46a0943ba23250eabedd655111d3fae4a096651fd55f663fb9432afaf4554bead3dd2f155f4e17c896105ed49ce939911cab7b4f3cade57d18fee221a9b7c90b26dd5f3e415907aad231b2c9f753c5a3b624cc01b93c523fd3a7637888e3275158beb178457127624cc2118e9d2d2224da9f6cd39282e34ea936d5152cb54d7649d876d26b95a46b4897b29d3b57e4b17845712763a74398930910062014a8a965aa1af18ac2cd91ae9d3b10942108e9d2da624d2be0cee320f53a76b1789330846115c49d8e9d126e5a44b314e9dac5e24cc22b893b12825eec39887e508b2115c21284212bf224d42ea893b04965214899893927de3a744829352ab7f16ccadf562f9266108cb17845d12761cc4be0893f2bf25eccb4897a3126d4b9e02480a725cd4eb607b93acaf0300cc962562faf8217a449f96432f8224cc211962f2d225e0486b81c5126658bc49a950521ad5e0649f8939121e16d4bd9893b2bf25e04b5586631daa1c04a8a87c6af671f9439887ceaf370c041828f9d20c202ec866562fa1ae072cbe089372c5e1aec2f4893f2bf25e6c2108933126a10948c7579b92721b2c74b86512f4a55d4bcd57c787065abab17c933126a5f0421284212c5e1b2c8c78938ac5f5c149478b41169258bcbc38b2d250624dc8c19081170a2dec7c78c4b25664a4cbc48b8925365d0494e929f1266104c211914919ae24d4a079161195e5f042f490d71a4e24fc55784212bf25f1c49a8933084a10848c757c792722e3cbe397b31f2635d43f28bb1158224ec6308bc924da4594194832324ee45549529269291a314c9ee92732ab25e2c88e978519524b249538cbb25564b2c6678ca52baa32dc7948ccb2b223df469892bb27da4b449668c99097201fc1be80a92ce2387486557cdaf7e4b328c7c0a9231d5f2e2d895f4af9323cc476894ca69b4d344dc9062af8f24fc49c890f0bd220349e789390d9617a449f880d0cce5ee2be2c4cb2f8712b491457c1a1ae072c21284212c0e24d2bdfd2c925955ef637294e0af7702a449a51a78d86469abdcc939127e40b42b397b7927e243cad99614af6b194c32a8efcaf67243c7a78e972c215ec63778848a1af24fc86b8940aa27544c49a55df928223a4aef57afa076485abd6cfb520c15cf65d2973d174d3f8e2d88fe2a5171b348d0579b927224fcbd3902d121e5e6cb085285a50a458496853ed9a4e34749f68d2d25155eae0438efeaf5316bc8de57a7926e175444f9618a517350c94554638f42518abd2c6cb0d695e8e3fb9308af2b2d04bca57a1839a199c12453dd98c224ec625916527b93a7674e935c9ee73dcc49f52e18bca16bcb644ef79dee4b82bc0c423083a104c21091370bd21094a11893f2bf224e4bc085b5121e1b2c74b914f0ace4c3abcad4932f294b86374880325c15e7e37492e0af3b4484a1d579b8f1a5852bccd66703e55e5e44e871f11254ee60e791eca7774eec88593f52772453abcad081283e5ce2b92c6ef2e495e4e37486ff24255e4637490b2af1f19b43378ef720621bfcabd578d8c72190478052e38dd24b8a943d39d09a24672934cba52e762e9a8f6c10f23d93dce4878f58a7073c34780559f91064662bbfc02f2efd49fe93f893ea6ef1f843c69389243d4f063b58f00a3af00d48eb830505e94a2e8909073251640d482793c0a7db24fc6938d2d27d93e2e945904eae0b5c147c5574399165d0c9bb56d5ae865b52b9cd7392e0a567aac0d7432b01444e64597052e722f3c88993831ee649a49438cd8a85b5d0ca164f9999165d0c7cc53dfae0a5ce49ef5455ae725c14a2a5167ae86459a965cc8b259549c6b82973924e14a9e64592a6a0bb322c82e4f31ae0a3cc2940cc8b2e0a5ce45e79280a4eb5c14b9c9274a4df5c14b9c926ea50b322cb9c9705179e4a12a49d705292549ceb82973924e55246b8297392921523eb829739291d3e0eb828f829f035c147c04f97ae86322c7cb5081ae724202935d7392e0a49aa94ad73925293dd6b9c8f7516ee2e3281ad7432069413eba1904eaf17322c6495789ae722dd2bc3d73916e55e166458c94a0b317a444e88010e3e416286bc90121ad5e0e08d84b707a55e0620e84130846109421095f9284624fc2da87f720955dfe02091d6a44b2504912898d23255df61829060a6d71a3c9b5577b806a4b1293fc90f2c29446eb9c8c8b2e0a446c965974524fd50eeba19073287549b6b9c970516f649bc93692712ef341fc5c75777926e04548e38e2103e1505eb5f8f0d282d3af675c8ebd107d5886ba18d17259e3344aea95272c4250b2bbac03d23c15dce7bb884113d2543abb8cbb116f63e4ab60d76d2d815dbe44f85df111153ceb2a889f29e624dabb6c8e300fe24f2b02c5972c095dae39887c8aed308ac4a55767a4da4552bb2cf270c395d8e49b803d2ead5d86b2a8888aebf250447295deaebb2674177575b9c1a462abacceff1f3a0a2c17b5757926e0444baac44723155d4e08996c2aea322744008888aac3392c7128efe9c1338246f69560ae9f14cc780574d8de25bdaba5c123021647b2ba4c44705dd5d1eaf38940ae8b317cabb8c60ae875d0c49f8d8712223622ba1cd872bf63622949d73916ea4a4aba0cb9f22a55cfe79395fb10a2))) (q (ReplayFast.packedGroup 6 0x1c9cbde80a9309245dcafb95670bda3aec75298591fba4a4e899902cac5717b412456fdadfa5ef477e5207a1023e3ab4dc93f0fee250449f969b0b6a24e40eb8f27126e24cc01e95f9126a02a4aff82611cce13a47ee85ed3132221c39d873105ea24ec72b8301060a52d47a48f9d293e132c11091b2ad3725040e595f9127e412c49b8933007a24d4054969b126624d40548941240e072c49b803d127e57e4b15826130b217b4c4c88870e761cc417a82f112760c0418294b52f3558ae6258bbb165e3e349599789240e2dec5c38933126a2b047c0962b2f0e2e0cba08bc724ee52345a0928319ae4a4c94d8f45253e57e449f904b126e00f46ba8caf22c2352449c8b8f1ee62e6449d8c6122ca4a946368c832f0a4a9c95498a3126e24cc0549165127e24e44879615312a2e3c4a095f719ae312c6ba8caf1776349c8b08b2f1f1a4accbc492931a9217b479e8fdd0ad244cc12b8f43205a42a443188611d763a8c9b784e91cce24dc01e95f90f064f74c0b96551caa224439d87bf2a5642e4256823500fe56c29b7cfdb26de1f2c3e2909322861dc43b7887f2e861a64b7694391a2d628e4479899110e1cec17a8323314645ccbeb569babfe4d1c1268939111e5a6c899890f1ee659547768ec91d2e24ecbdb9611302e159c3ec837d1e864ebc7788ed11de63f2a9eec7d906fa42e2903d207126e24cc6258d75128232bc5dd9161165e3e3495997892526352466b8935281e02a4aff8939171e3dcc8b18ac11276318494c8f8122ca3d14b15929f2f0e4a945c48b9d277a2f1c93b948d18da320cbc292a725524f7cbb88bc322aa4f74bc58ca91976333caea8f292daa56446658cb71946510464c5207abf224fc8258937126600f46258d75128232bc5a08bbb22c22cbc7c692b32f124a4c6a48e67131e335c9038911121e24e45c8893504c261642f68157111e221cc4c873b0e620bd4178893b18c2395c191986506fa45942339299193211a4b828f451ee258ac941929f1ebe5e1c9528087171251ec82e94a9178e4aa484092772e0652345e18c6d22aa320c9ee97853149481e66b95f9127e412c49b8933007a312c6ba8caf165e3e345a08b49177645849599789252635247ac93f5127631848b28935240e61642f6888f110e626439d981705ea0df41918c992fde2d74bc38b8925363d1494f92a520ba4aa4b82928321022e14ba08bc724ee52346368c832f0a329c65d8ccf2baa3ca4bee520792662eecafc8f59126a02a4a07893b22ca318466b8c4b195e45845978f8d25665e249498939171e458c56092991f023d14b15929f2f0e4a945c48b9d277a2f1c93b948d18da320cbc292a725524f7cbb88bc322aa4f74bc58ca91976333caea8f29127e481c38095f7209635d44a08d492b965f742b4888f2bde17b47ee58a5af16628e6548cbb199e575479497dcb14309840eb824ca58f49d483f92c6afbb349c49f90a9105e4ad468b97dcb13f1f5439387ceb13b1e8ca3a589bb12a40a2be7c8292f9d6266b2a87f72cbd625e39b95bab12b24fc4878701101e5852904c6fb0dde4822a1bc5b5286d624eb159786b1233204bc5588f926600f48ed588da64a0e6caef588baad24632bb1c93702ae5d8ac44d837310f1604af5588598a6615abd2c5e92f4961bec378baeb10760cc2f69484b1033bec9d29486afef4f74bfb587f82523bfac3ecf9d229161ee39c87372b9561e601e83830892605ac3bc6eb0f725bdabbdc0b52ef561d63e887e30f9d61ce1328252b0e33c64a4f53bb927224fc2f486cb0b6a4eeac37d163172161b644e87f7111d6176c2e911cb0d73ddc41f5869aad20922c33d85912695aceb598938b0cb2e945d3822504463e72c31c731306d61863989836b0bf3df4698585daff64b1aadfc6532b7d616e625893b18c24594bdf56b598ea31dcb5a93c0b0b302a4a4254b1a1860922abbd78b2aee52c2c2bcc69303961561308fe0b0a7095c9d18252b0a35454b34584faee241fc5d7584d892a11ec0f5584b913a612439385810b06437c44858498faa1c9c3e35755926e00f4baa5847833e2d029e2c93307fa550c9e258458e4e60dac21d3252865610649c8259227160fe5e39276b07b34e4b5f8d3aaf070e6c7679782b0773cb486f888eb0732d74bc35817b02e0bc2c1bc88b13d2221ac1ad0df1e7a223ac19d6551002223ac18d6552b4560be0ab9244a9470c8ca51582d84c20942c15c94110024a5ac14d66703dd609e3e38935296660961308fdcb047043ca435821a2b22d52c0fc4472f05607663f978ab03700f48e2581980f23e72c0bc2fd05dd60562b1924eb0271f54a8a8f5ab0230c1c1889148b01f0ce4b33580d9f1a4accbc48b892e822e14b82980ba5064202c04c1cf03a23bea8ebc2c723ad54aea27952b2fa5601e0549484b00b0de4be9580386464752c00c987236d5ffe8408b84affb20e441a90b2aff742047c9504f9daa221a8b9d771175e420493d94a89edb3db48b9904ea4fb4b2493e92caa8f351e444751bb98aa31a2b80cbc32e025e2abb2d76523755fe663f97f7af16328aadece972b795fd649b8151238d5fce9348f1127c55fc608a8f9cafdf2d4c5aa94a91e1a5e32bebcbc32fad5dc65c29770a7774eec49f5771971e55745cc9770afdb32dcac957eb9206582cbf4c8e311b95f9e5e19154afcb) (q (ReplayFast.packedGroup 6 0x6264afc9837121e098401e80a930f243fc39d948505ea3c142b495a706020c14ab487c320c2544c8fa8793293e07f4add507d9f7e3fdc83e57d1afa2599c39d82f52a6612b4a958255042224d405480872f3554ce0eb96572fe207c283ec2f530f20f8c1f2845108c246cc91c8dff1f3a088410e952aafd724cc49b803d31466264c0b837d1932335cc088c6130ce0f7c1ec90ff165e3e342318b4116924584afc8d4922ca312c5dd92b31eea24e45c797eb30ce118c49c8933126e00f4c519899302e43fcafc907d2a6662641ef83d907c611444cd84612bf260dc11d8935015224e42da890f007a61e487f873b290a0bd478285692b4e195418083052ad21f0c90f8f4923ea1e4c34a95bb293d54cec1b8935015224e42da890f007a61e41ef83d921fe0f8c228899b08c21ceca4282f51e0a15a4ad3865506020c14ab495ef0f86487c7a491f5049a1e4c34a949f08fe54ca83ec935015216d44878937238a3f7489995ef225e18947fe85670ad2425c8ac948501d63dec83e57eb96f65f44c0f87f7170e1cecbf58d1725362e74bef82f51aea3e24191832b254a49a482e8bb3307e52346368c832f124aacad08ac11f024a0cbc38b8317322ebcbf38c5318d260746518cbd2c42616cb908f9321024e7ca5493bf1e1a4822addc4792a65628e49985ed3146601c49a58a3926e619c499803d07be0f6487f84630bda628cc0f87f7126a072c054825104ae503c5978f8d25662dec5c38b8f173a24e46258bbb1eea4a6c7c48d1719ae0f949dc98790bd617945a08b4908a211848b095f91a924594557970725065e1c9de983f291a4a8cb3894411932417456097952e063e4cbf38c532ab25e2495595a12b761fdc8b2873b2fd61cc4a958d7518c2442463492a6ab772244add844b1dfa52947828f9d1fee0bd2953d721303a616cac058a3a1fe24ccc5192a7126617b487f898f31463e1449a52a7abfe24d2c51d0ff1272243c2da89350152628c38087371e853e16054982ca6ef1e2c3f39376a47b077c6e4923cac7b37246e5963caaf739dcabd56278e46589ab36ce7d0cd259b2a45c39f038e522aaa3cdc71b8a551a94ed29d1f093d167a28f84a53f4a7494f4f899e8a4a7a81ad0351f113e4681a8f90af0b5e1495356edaf0a32a2bc4d785194d3cd679a9788a5674accbc45277979249dabc3cb5f2f0d3e5e94a8f96ae873dd4ba14f3f927a3c3479f93a8a1ab10dc86a51438152622a912d225128148b69168940a03739dc80d58238382608ac3bd87712795e4e3fd9792a1af435c49b4e9d9d3a24f2be2d7c5128154160eb9504aba739ccae956999d125a62a6ec7e512764984a6e9082ad5b5ab449d4f439cee55eaae2cdc72b8958a64649628a52f4a5c4a055bf8ffa56fa970c65325c15e060539780a097412c49f53978b9e4e5ab2fd6552cbd46fe33187fd0b664c627aecf771eb93daea4a8f6a9ecf3ddc7b3586fb0de5dc2ab0ce0b2ac15c0eb8197709d773a4c75d54858e6e1ce4ae550ff9282240487f577b82b65dea8ebc15b23ad619eafc893f30ce52148df8f42a23b00dc07681a50086470a963d2c722394dbe9dc8efaadfb56449678ccaa37f1c9caba85830b0246fcb7e4f43b0925212c4ac6cb26f1585649c86650ad21b2c8165503926a03b4a81529381123bea8cac1d1209f01cc0f557ad80e6490a9e7c93f121e4f3abdccccf195e32ea84dc2a123e95216a4287f7127d431603b90c4a6b715a49ad57e1810a5f82762c153029e3beaa48d491223946f63988886a90b24dc499803d290a06640ce98670bd257e49179655111d5e3ebc796a2a86f24e448786cb286d491e36586510d69533e8878dff23654a2e484928aa90b619c49f95f90bd252144a08901101a43aca678886a7834f0490454859266619c49f94852aea24dc49f85e9313200f4afc8887248e1cec39882f512761cdc1918301060a545449f85b1209624d4a5985e90d621aac8de86251eee3b1484d97b903665eb2a42d485127e1fdc4998937127e619c2f49899007a605c3ec87c72a9a57e4c338933126e00f4c0b904f0fb21f2c39d82f5060a24d439c9261127e075c0548261296a4654bcd8ffd2df64d6c82195eaa90b596c49d504f927e24e4487904e9c9f2ebcbb3586fb0de5c0ac07d80f2159395e6578cb6a4133f0c98792091e01620e81896a2a7773c3c7e151559e023c448565271a4e24552827c93f0bd224e43659395209e4eeac4dc89d0de220fa912c4b51f424892c2cd30f241d4dd63f29374b0cf24fcc33893712666164a098934b0cf250448090feaf7b434425c9636af6f072c12753cfa79e5edab4dc5b124c9616649f9859120243fc4999859127e2034b4d97bd12695a6e0e58933127e616440689012bf224d4054969b126624d40548937007a619c0e5893f30b22034afb89012bf2399c23d84e911c6501cc4d8939300e620cb2b85ed110e618c39d893b22920bc472b8e4f1f3a599c08a81f0ad3757fc9a38fe51272221c899960b279e5ee2c33c93f30b2203448095f911d256bc46e89390cc2197caf588870bda619c4995859926624fcc2c880f2d362504afc8935039602a4c2298490bda17ac79e8ebb290a09447529292b14717b47b9cf3d1fba15a4af7585992665a6c49a89412f7a24fa9dbc4b7276d45de185830f23294dde9bb8938af7b) (ReplayFast.packedGroup 6 0x17b47f051c7926a2b048e3943ab047055cc114e51aad23f72b11c5af2c45556669c94fb1a7550b608d84b72abe5e0ac51c8e32c165f42a1dcc4b17762cbc7c692b31eea50ec5bd8b8725363e248b2986708c62d045a48f8125065e1c5c18b9f22a660fca4692a3126e5dec4c7907d314634a4a1684511336335c27491611a92399c4998aaf288200f4a07973919323e3cc27905d2fce314caac97892556394449b8933007a13a44c795f91cce1cec17e8ff7306e3c1403985eb0bda60c48ef94a51f6a527c85d84ad03dd394672887390e621cdc6308c69303a4fe478280731e7a437c8ef965f293e12b4bf84e5192665dec8b2845119ae13a44c791612bf2352473398371ca217ac2f68c611fba31a412b981d2a564fe42568f0530625fc28e3d43b30ce118c49b898f20fa628c694942d08a2266c0ab9823293a47b479383d71a72607c68b8b7b165e3e345a08b4915823e04941978717062e3c5cc8935126e055c7ee82572266043c8e38f0718962eec9598f75170e4a6c7c49165173e454cc1f948d2546335c274898f22c257e46a48e6712662abca209671007a503c97694f32e7232647ce97031f264174bf38c532ab25e2495595a12e0224cc8b28d490e760c4416990e718c2476c40080f11aea5b1c7cb5701aa564424256972103e23e1c85d981d29523bfc651911b037632f4b1086251aea17acaa795eb2b4550eec518d2922ca263ca16907d18962cbc7c6986708c62d045a48bbb22c24acc7ba8937126624d4560803d281e3e04941978717124a6c7c4943b18962eec5978f8d25663dd4c33846316822d244c78ac11f024a0cbc38b8925363e2449b8933126a503c01e98a31a524594a16907d08a2266c66b84e922c23524733970127be3c1c0ab9757170a3f74ba58d17173e454c130825711ea60fc5c7955d291a5f9c9518c532ab25e147008c992f124aacad091672a5639bca9b92bb0e6257ac63086552fa235d4ba152bba2ce459449b8e5125755c06c338935126641f4a168937007a5decbf597010e763fdc7829810ae03312c5dd8b2f1f1a4acc7ba986708c62d045a48ac11f024a0cbc38b8925363e248b28935281e3524c518d2927be2e145cf9153307e523495189372ef600f4bf58c9920ba2abc66b95f92e0223d46258f8d25663dd45a48f8125065e1c5c4929b1f1245945c28b9f22a660fca4692a322c21cc4c3d8c611e0a569c2aa8c6d1df61f046419549195e5e1464c90b91dba4aa4bc487a127f260746348c532fce61bcbc6926aae0360dc72885ed18c23f74636826119065574b8098672bf260dc2f585ed11ea24dc01e91611a923264bc492ab27f23c14c188f3d2292605ca5286e906461f646f4543ba8f660fca4692a32bf2118c49a893904c23f742f684e902ae60dc3988c6117225dec56091651896335c4c78bbb27be5facb818c992fce417462995592f124aacc2b943aae8732bcba15167a2ca1cec18892bb98c2615c47a8d1730ce118c55791631682335c8b08d49165e24dc64c98111946195465e8ccf2baa549c69892bb2fa235d495e9621206a616c7cd97211f1649d488c8b5316aa3504b3881bb3079380601e92d92c7e5b3c700954306be5f92be8c905280d6046afc88f5306e17ac79e98310dd23d0cc0b87d90f9e1e0c83d57ebaa923e9477d4de99f6e42ca728c3070fca5f4c3ec87ceaf1b2d4cbc68b54a87724e449a943b127224d44cd95f91a924fe47828fbf01120f5c0948fad22fe381c7158f9d2fa639448b48e6121765f948718de91ef6595439b8739306950ee8bb80891fed4fe69fc8efaa85b24d40548932a7f355249fc8caf1932124c65d8ca31aea333c65b95d51996498cac88f7d285a34c481c8d41257650ea83ed86720fa123c23e83b3076a4c94afc89372fd66044c33907d07ba4c9449b95af2fa224d2c08c2490bda55a444398330e765fc2b8fd60b2a1141f66258bbb165e3e349598f7530ce118c5a08b4915823e04941978717124a6c7c49165126e0f7449a97d1076635d483e83b52e3e2e3c5ce93bd307e523495195a519ae0e6c68b83d51a724c94c518d2922c257e46a49347111e112c499803d3022605c630837d18da3264641905d2f124aacad092b522ce350469895272baa333c6578cbaa0fb619c1d983b507b60f74992845108c257e449b84e92fd641f449a82612ef63f7497d85ed0112428cb2f821122fe0864b3382131ca2562a83ec93730ce41f487f83b507665fac23b93252bf2475c5c7893730ce41f466b839b1a2e0f5469c9325314634a45978f8d08c62d045a491611a9245946258bbb256617942f5893515825dec7c092fb25063c14bc395eb1e7a60c4bcf8c61126600f4c0b8caf06fa52128ebd0a32cbe1cec8eb92fb2fe324ccb4491952fe24522a42cc992e8541f6c3383dd126e24d4be8c93904c25dec7df92faafd7430c49950ff87660ed499295f925c243fcbf583b507660e6c97090ff11ea4c94afc85ed0bd624d4bbd92fb1e0a57ac79e983111223d0c3748933007a53cc7d298172ee61f64be787830f9d5fae851965f2bd6475c78292faa1ff430c49958a3b14624dcc3390ff07c60f9422884612bf224ccc4c9879007a605c1bc97eb03ae5f4449b986707be0f6487f97eb03ae24cc01e98a331320f8c1f284511336118449a80a904c257fc7ee815720fa))))) (q (q (q (ReplayFast.packedGroup 6 0x58ae65792ccb10b6214651545d82a25172ae6c4b307065732a50d5f9294258acc258727306e17b4b698934ac5758ac49b89332bf2619cc3c965b0b02618ac3cc93b30f211844cd8451300a238c40085e92a16597cc1b89390e761ce439b89352292620c191915301525df2c02d8052bf258acc3385e9306e1cec2288461126e24ccc3c94a1301e24d4054924cb01f603c0548934b01f24dc2f4893508c261e42288939301e0714268977b2ce2463c13096772fe23e74be19149293e628ca95515392721344a4f8fb5081204a41108f3b0932537aa16c4b900fe07bac02c935126e58acc3384630bd26014afc98370e7624cc0e5942d1a2e6184630916518962cbc7c692b31eea2abcb838f9516824a0cbc38b8925362dec5c18b9f22a64a7c952845108c261e466b91611a925284a0780a92ef651045608c9927be4174c279277291a31b4641978925565684bf897c32b02527ca958b8f2efa096c109918f31464522ac0c1cb18c2312c59789372f8654ac73891c72ed249cc938985b259231547c398912b01628e0bb91b4afe311442309879264a4becb2f80732fe244ec71bc4ad293d58aea5095f9126658ac49a8e372da624e42f698a3306d58ae0e589332bf25284b1589372942072c49995f930ce61e4230845120fa5f0c7148934ac5724ec39897bb2c5660daac0cd752b01618e77b98629c53581c05485ed049a60dc12b873b2a555f0e26497c2a273095489c5103900a198c2c885a72ddd5df6180977ca9431084a5058459a2e4b4abbfd77f1df545b68ef91db25b253fc8b656a98fca5aa28c5c93f121e1c14b5553c59ffa1a2ac21d44903d55886a4a96aaa38701148e1584f96f62e0c7c7984ea87b32f4667536f91fa482a8e3cb53036e2d52a50d4a1238e57e439385e9306d399e5bd926f2e425de4a48584783ba611a8b9c7d52dee3e664dc91faa943471c2f495f9294224d48e38245126e24ccc3c986708a23e648b991c72bf2399c92654a1b0c224ea926d8370e721cdcb7d873b12721344499803d038a59c4c0796771f3a537cbe982f51e4e1f64b2a96c9307654542aa8f4b0f961e1c9ee4f99a2e6471cc02d5f9306e1ce439b92e12b965454ad35173a38e17a48b98245238d603ec0798052ccd45ce49b8b2f1f1a4acc7ba8b7b170e4a6c8b9893920fe2e445ce8bb3038a57e4c3398370e765c1c7ca98611276118ca168b411a2e4a0cbc38b83173224d449995f930c224ecc3c916508a2118c630983719ae510464c8939038a134439d803d189645846a48e67281e59dcb388f9d2fa60bd41bc98993066599c6948d7529be0f5c5608d3927be32bc7cc5173a38e09148e38935048224dc49991c730ce57e4c30893b30f21144c1b873b1cce59c48b984d1249a3e74c07811503e212b4a95949f294145ce49b98672bf260dc39d8933238e618449d987908a2399c8b9848307c2121426495c5293e44ec03982432ef64dba8b9cb7b165e2abcb838f9530ce471c49b95f930c224ec2318b4125065e1c5c18b8f173224ccb38940f306e1ceca168d1728823264630916518963e349598f75170e4a6c5cf9153253e4a9482e987908a2628c6ba8cd722c23524733924d064a0c8cbb494a922e6420493b8f93291a5d9c6368c53287a31a4bc4981d2556328cad08cbd2c42616c5609272a13f1e843ca54a184b6397e0d791b4a49b57e4c30893b08c61b2c499987908a2266cc1b87390e6e562439d803d1cce5f4c17a87d92caa597cc1a93250ad216049268f9f23be401ca4f9097095a18740f78e5f2941603eb33833d301d5be6b7c8227289d3bde2f78ef71e59611e49c826b1f7d5da65d28ba722125da2a16c4472fbe50b28e3d1c71276596ca5987312bf224d4c1b9847238e24ec3f287310f9e1f546258bbb165e3e349598aaf2e0e3e5449995f92cb652cc49b98672e1e5e1c5c48935213e2b04a0793df170a2e7c8a9983f291a3dd494d8f8918be31b49508e6709d24b7401e91db01de03c4a9b984323ba335c8b08d49306e42ac0f293c50bda3a4c64c918b1a2e601c82e9655308a2e3c8738d7517321fdc8818d292f124aacad092b5257a40d47cd8f8b2232350469895272baa333c6578cbab08f17b4c12d8251271610e8e3893b0e6224ccafc98370bda610c8b091c712761f9439887cf25ba24dcb2d94b312661f5401e90ab1932312c5dd8b2f1f1a4acc5bd8b87155e5c1c7ca95f930ce60dc2f68fdd308e4a0cbc38b83173e454cc1f948d1eea4a6c7c48c5f18da4a8482e8e67131e13a4a5591db1c5250ec63a8c772af243bc2569776a877320cbc492ab1d26335c6a4819f126a2b04a07980727be2e3cbb88f932fce50ec6298f87259260749658ca3259e32f46658cd11ede498c9e29621308a35d2c21c935300e24e29e2c39b278a607ac22c73111c62004be8979f205150ee59789372e4252449d99821b0422d4ab71d6e31a79471e8e389352bf26124a59943b238e24dcc3395f908a2266c73398450e4e24d4bbd9843309252cc274898f286660dc97088030bd617b477e8933263600f4700974b2fd561163ea87270f9e498449a9849296613a44c78937308a50cc2f585ed1006437c7ee98271d7615a4750913304ae24cca209671262e5a6485c90db0f461e143c197771d823c2c77f97e522e2101caa1837928ed50ee49c8261308a) (ReplayFast.packedGroup 6 0x535e9729198b18f25047ea98c6ad0b044c0f85011926a3ed477f808522fd5f8677d98092a5a5f8271dd0831c76468ac7cc4f131f14a5ea4a874f2345606608c9818b1f3636c1d0845d02d210d421858fb926663a4a894fab8ff224fac7ac941233246740e69480b1b724cc49a92e731b62504471953f2bca24fc49c813104d663d499283af075a467494390d91f563beac7ad8db1282238caf289392a7e24fc0988933126a4b9cc55845d31ea63ec4a088e32bca24e4a9f8dd306525374c7c832929ba374c4a088e32bca24e4a9f86f1252e4612c7cd2790fb21f2c2c192970b021ba4c7c58fbb1f6250445490112d0a535ac7dd8fb0426085c10c8215215a3e74aaa82a522921354c64956121a963ee4a088e32bca24e413594812b853eae7d5910eb1f34b94c7bd031233163d64a081cd21b2466c153923ab1e7417495458f18cce5a8ac6dd8db126563be69383e71a5163b621998eb864e4522be3c4e72f8d63a693087c4b1b73bb449a58bd86460ca4c5e564bb0124d22927cfaf1e01535e4a088e32bca24e449a826b009e1f54a9f893f02621bc422e951b292a0a9c15294d72a2a40c477e8f9f295a3c14a8995191da23ff404381a1249e53ec711950f1f6a592cc6d551babca24e449f89412a3648ec943919b0cde4b92c73c15531cb4bdc0d054d3a8123bea884cba5174e4424934822b0666534ac71c6bb0b3a46aac70c59b10ce43ca8dac193236945568aa912ab1bf436c0f856f98ab219e2c5ed8bd2df161ce2ac9872b1bb525485f58dbaa5a3d2284fc8eb0f3e5d32a6ac4cf07124492926c7fb249938067008790b1670bac176914cb1b318bc8d75217ad2e485a848c79f212143a63ba8790ac9f23d4b2758d3a93a633e1528efeab0f561c42258ab858a62aab27c8a92c9d5786af597a29c63250432e88e92fad58d685696351dfd631e48090eaae170704b855011915216544059010abcb250433395e4b15762ac49958d19c8a63427dec26b1f7962aec55953f318d635e10a98d6a9ef011c84158c7b18e62ac4a0893f026224d413592e729ee4c9471895e128ca022447190d9250e443aa7bd8ab29ee1174c6398cf126a4b9c135804f3156250449f813131a60a4486c970b2a5a3bec04490691f6a0854778948121d2436c333919ab1a724d497398c704d662ac4a0893f08ba238cc6998d9289a5204ae158d988ba4d14c5598c7319e250449a92e711c6634c94b98d8a9ef250432e92eaa52f2504471893504d6013c49f81312966160c2c0967d252e4b94a7b9199233a4a1c8189481279662cca6a944d29f63ff484f58d99282533497555e19c625782c6bc2172a61635644f8801107d634e4a081cd21b2466c716923aa1231e6c7e185332121634671c91d2abcf250432e95e6aa7f54fc4a058cf9c8a38e4c6458cd916e2532ae1d5c31281632eb3381eeb19324fc09891ccb18f62ac4a08939120a199c471919ab18b0874a2755a78b02569ac61c63303416306b958f56b17f200ca8a53e5927e34a481c93e49f33418c7e18f989da305b476858bd846208b477f58bb88224722c5bc7d5316d62e68608430b16f1c9c3e758b587565f0ac59c93512724d0483480ed215962c649c826b1ebd4c8e0e79322b15f06ac8e44f1581e23c52c56c1270341424684890dcb15724cc7768934a43f486c90f89d3127162a60e892489c8338e47208e8aac6b01e4b1a58a78e625652a50d4a12e555f76a4a87051d1562961b0835923254416882834c9ebf24e42688131221d51fe49c84d128fd556e5c1955b2fcd44de21d9136af8f10dcbe34f719f2a460cc1c4eed89e202a47765865811245fab3ec93501d659f2b6ac93f024e0ff49e54ef1842a3bc2bc5ce391c82411a779c9332a5a3bec9248df11c3a3ed489d4ed182ca3bea778c11903e13bb60b482652c015f5e8cd89ef23313e165d79276a54f1a74b45973aaf3759543fb8890b0f35234c3c5817ae0e605aa99c933155e5c3aaddcc832f095216b9091631ccd475eb2a883ea147399c93a90a2a1ff454462550a3a2c65c82765cecb1271605e7ca9838b037606c49b58118de21d2a9fac939127e16d474b914f27ea48829f9c0a927e54fd675693f4ae8761ecc1b52bba76649ecc104e6fa64a43da8b3ce7f214d5d5e25b81cb23253e5e01e815725d9615e49d8c6122ca615ab63d13304955c063f3890d0d9e4682765d62f25214a5e4a092e5252d4fd690293f51d963c029fcd7211f374f8c7859268a06b40d47cd58318e4e222aa3bc79313b61e42c13d131300938067fe9512a86702a449a52cbab0a4b42a5dd4bb0b021f2abbbc9390d9619449a750efa4ee4a72c02c0a9300950eeafe8c6c9c530774921534f927216a4347934ea0fb0b6416a914ca6af1e849ab54a19e0a43029c7d335271d38de2598e36a0a726ec829577d8b6a3a5c312977d1e015ede0ae912d12e25eda76cced91e0158beb1794a0ab0344c4129552ba66a3bf429b86cb225d628ea528efeafe3160c2c09515262a493637494e0b01f52ccb388934b0e719449b586789eff3ecca6f4f919f223dfa8c5c93f0b6a462aad2c1cb2b4a61ca9a7d05313764d3aaaed55d2fcd5df631a863712995e66a249798a3fb15642b391fca2a726a48c9550baef65524898579f90065e7ac02c15130e5618e7c09282b0f331b4c25cc832f11)) (q (ReplayFast.packedGroup 6 0x664e6e98dcf295166466ec8dd52951663e793819b0c45663601e92ecb31700fc8ee5173a2e624f2b6ed3452db96626400994eb30f2004baf52f9a5f224dacc2d65f05e53dbe7b78ccb199a458464d92ccb307436c90a596fb2de24f27d5c7f9232d3f267e484d11f5623728c3d187128166067879088b2ff23ac477894cb2fb57e44475795af2a602a9ced39d295a27ac8cf58f7b1ee2502cbdc93b200625948d251379eee043c80c5979b2f21cec89b59798e6224eacbbc5a50b224e3abcecd3d1ae65e72cbac93f23a225ec8e651cb842a068c8e55373998a56149b956739d0e3a0c49f88bb2ce565ce9f491aea5eb24f414c92f4b2e33814865596f851e485296bc0eb25ad59161469644b2db10ec815584192720714c20596b838a599c0f85953b2a624facb4c32305ee0bbc39d82c72caa6434caa563391721fdcb1959679f6a0884a4f5965917255d48de590db21a222acb1d465128165860e686670cba433449c595f913e00f449b595da9665102c88c93b08c6013cc889674b03724dc21d981ab2b72004bb74f259eae3c9449a53c1a78224eab84d709127165664a09465abca27aca3255d9abb23bea714c0751c51468ea4a874d23455c7621a971cb2af3ff47d6523f854e48facaac93f25f6654e1529658b2a33e74c5e807d03dd4eae2ef93aaa1a306fc868594f913a439aca6d8392306624ac05cb41126e2cb48c1980a9c333864911594b889a1154a4f59498bbe24daca3c4b90396584aca2ccc519861b043619940b287072c25c8e1cb1bb63743c859418f4e1ebc4a6551d927e1344a8e58ff8fee63fa95fc6e729c1589e7da95432c4d3d967b292bf216564fe96e984eb27b24e47098dd52c6964ee49d978b06464522889d28125a2444cc9cd1611935546649f95191dfd384e49c90ad1dfe07c470994de9f7719b47dd593785165912c27c933007203b48ed586fb0de613ac9ad4452fcd64ce3f29078b26349eca54506580fe24caa88d51120c940563f29014b25f3334ac85123a24607aac96c29505f564ae8239083008a012c77f82a11df54dfe147937eb25359dc871592792660df4019914cb24b24ecb3b99239dfe3e741529046ae5f10ec6e78dd12e5d648603f94db2311382e7bb81ea9c07380c70554d380f647fa8c4d18929a5647eb138efea70b02149c2591d91ca52f2c8dd4b323b9646636386cd227d645e7858fc4b22b16c49c75905b20a2502c89c6bb2c7e24dac88c99d2361643e802990d93da2222c85c07d1c0a0daac84c5ed31ff22ec44757758fb25dd28f4d3252c662734b8555cfa906573aa8fc93d2a3e47a2705c93d1c16547cc7f5907970651ec5cf93bcaeeb5dd4499551b9e4e16d4887518b927e231c8c5590392761f943988705240563fe7058e0323d15116b83928f169260e45c2926b30de49c2c7ac65b23215c2e44f8888a1d33ff43c953938b2e4e4ac63d277231e5dc2a48cb9129215f5e0399560ad3b24d4560940f2925485e49b903b0ba2485cb4b969ca42f24dc2e8903b242d422e992839b3135637e9248932a0d7370c7d0807723c552a6a549183126d461e333919e9e9b2504480919ea85344d4449541ba83624da84cc93f264e4262834c9351d9e4db4021825d01ea3d22af3c94109e24d2aacfc1bf28ad5d1e5bd8939172241fc94058ab926601fcb1f5779955e24cc49a8ac1281e399aac1c7d72b053ac67588eb3243149c6b83928f169260e49419081309e2dec93792712ef25d9aa12c43b2849636eb2e8fcab08b51f48c753e5a7ca611469f4e318a6651c2c7cc2c531f164162688ff8b1f363e4c828e31264a577a718d8f9320a38c4c7c8941320a23a432e98db3156117449f974702d2567cba3893f31f26414c6d845d126624d402782652a7a579cafd96d5015241a2acfc435086209148cd959f2bf61f1c3e296d512664b7493091491f3a50a4b655069926a24fca5a8f4901da3ed4a8ccecf2c4f0a948e85747926652cc49f98f91282641432e98db31561174ba394b3127e641435d98f91282636c22e9627127204c4af3939d24765b54aaa9519292a24d4027826b1f6a59f483090691d9e639c9308ffd1e161e547e188a30ba23d32ba3c43522920c8c49a97472bf65b547da905705fe48eab13d8f91282641447495e4b20b63e4c6d98ab08ba24d4027990504ca589c99283a307320e944d3893f1266461c49c8935128254b4835967d120245247ce90eb233a046410a81cd31bd589ec7c953f2c4d41ae4a08901288e1f54a9e906b2116468ca8997d7318e52547fe90e92321589ec8296270e623d5ab13c933127e636cb13970b126a099402798ab08ba63d4c828727288963d621a92e7229263d4c8298f91282117493098e905fe48ecc7f58f5a346544c1539292ac4f63e44a0893911c65792c82c93531f22504c6d98ab296616042c18933320a4c941cc89a7127e461c49c826b2cfa631c48081cd2062467438090db2c4e3bc4c3e59059266160c2c0893531f22504c6d98ab086a641413598f50b0616044a0990308ba546ac7ad14906520c8c85688e325ca63d2c82d8f91272160c4a085811e425192c81cfd5318e40c43809626aa37160c2c0894111c64b94a6b951b20625254b1354d79282238ca6b590180e6477ac7fc941299a220c87558fd9de258d2ab0c11b03d56326bb4832d2211) (q (ReplayFast.packedGroup 6 0x68ee48088dcb47357e422c85d10c4168de12a8263129568d60de8633126d68ceafc9974a42354547ab520d927e48344f69210b463230c398888ab45f61ecad159f1858a67c2d16c6f70dc63e9ad15c2a5344161864619860b4532e745d95a27a1be5c2aca7c727329d5d7644e975cab8316a4ae05a25926602a449a5a239282075cd0553a791c64e9ad10c93b200646c4afc9a12b43f2d4c5aa863d0c862532d0ec93f0fee22ec9025a1b8d8a1ad29c1d6b7270568665bd907f24e5532ea6590aca0771f5c3e8903ab42f4b743e55a15a61e217ab06c37b2c195f6639397d8a04f227c8135049913e4122ce1d6553385684e39d82c5306d543e7bb950f13d6210ad08d345107d683e49980a912695d76caf96552eb93d7e49c81311ebe443cafd919ea5bf4b7c4a05a0dacaa10ec44751f1851658baac6d58d127159d649d82a72ce93a6674c91f0a6d73c049b585670d15680e45d95e0aebb5d74d015a0b9282134482a57a5ab125e92990c12b2641426e146909ab413330c1b78cc4b40f2cb40c18b2eaec34c9420a9760a9ef24ec7ce846329ee512ad02cf9d054a3a2abfacdd91baa24dc08a92f72fe9380e49e8e0500fa380c915530dacaa227c98659df8646677ad01d65532be0bc2cb7c93d00fe12e4cb75a01916622544474f2b9276318479592a4a63f1cc498f59ff928219b47a659fd928219bc87059fb908e270442159f98b3a180acb4c29532d15d9e93a907f2ecd56fe2f795be9fe33fc44a05941b2823312cfbc323065258da748c3bf078607aa8abce1503215d5649b811b2ea95c56b8a91571d2167d62f499f39176221ace9c8a333a567c621a9422b3df595421a888eb3db04641e952f386fa00f497959ebabf624149144fe38cb220447f159e9896e53aa80ec3ab2039550eaa184030812527acf3cb5516a62e945d3973d0d4a4562cf2c43b058a5cc2cf1c7272ea167868619070a6cb4d94bd459df852a0bda8d6c9c92359666e49b8035333637bc8e259dda9661f12cedc1131b9a602425b955eb3b34ea483d87b71e016636cc68936af6f13c4bdb59d79bae376449d82c51f3a0a9422b9046a7ef058416593f69d5b4884756914eb3ab1fdcab153299ce64234994574f926e5d3c9e151fda6d63f0c8fe8f00b3a71c9cce459d1a26609949ca59cf8ace1e843cc59cd927e243c3829210ab9f02bc01995ceb39707140f859c98bbe64329c1d3d9270652a2ce3d4ff23213fae39b87391fd567162ea99c3901a22ec4475179a95645e498e5015a02a24eace0d0df261166fe9b590529fe320047f85713926603acb8959bd91ea1a4c3db887324154f0e49b85d527d24f0acddd0891e164dcacdcc9370b3a227c76f91352b0d66de3f2989eb36b44cc365824ab3673f0c37c9932a03b10ec80e59b1abf6241482a4ec7927240b42b3890f0b6a3b1c74b8f01261e1bec42f501d858a508abcbc8c32f2d40de03f9942a0a3250489890509fe323948cc5797a1be5e5acd7cf21128158a60df85830b0258a435894d732ba24f2b14d4b309e24bba87dc43b007a456a99ccd27109a34a276fc59d113e3b7a764d1f929fe4772cd6c93f09a20e6cab7544ba8963bfa749c8bb1e9d3a3eab48248a21b52043c759abb35639d4739910cb003600488759abb3561ccc7478e932cc64b74cd652df9202465c4e8919eb35b24cc38287e5101a22e4c81888711261d7c162832b087a657c17959ab91721f94cd599ad127224d4b4787330e0a24047398e7525be44343e78e8f0fb61f4c3af8ec90eca1c143f2815d02d224dc99c90fb2c5266ba764cec92e0224e42da89331fe224e43f286170eca1c1448086c9129a40dc7e9886f0ff2217a764c7e50e0a1d7c3b287cf0fb6240499c96290b6a1b2431190371fa63b243fc885e9fe324e405489011ff607349108ff10ace4072cd7c6c91fa640de2b390370f314b7e3f28e9325bd66ae40692df117266aacd6c7e5117266b4499968f334a24d2cd6c80d25be66ae7499174b3535644b15d62b19994ca62ee9328b34f52cc3588250b34b567c4c09806a20325044009100b3472414bf4579f8e5e5e7a8a9c94122a64392bf4c8012fd166862f498feb33f1754c7f532b926e4cac8d44eaf84d6013c0d0539d89a24e72a69c9331f6a534c77f5719a2365c62a00c15528015e56b839794ae7306fca215455a8aa5ce449b55fbabf6244449f4eb79d6e3abc90d599da3e64d14178599b926e00d4a525999927a39fc7428fc323f1665ea078934a76741fc9d98938a4af12dc0e592569e6b3cd45a992b31f1a2cbc596898316a9511649f893912261362848d091126d64aec95893aa73b4e744a059159cea64527cccf99127956960a895a4a91f523ca2255cf9b8e573a913c93f127204a4a6f8e25279564d6a479934a0bf0e84992839b28d2417a835c1d120d55c8e4619722a57f1fec95f590982ba6422891c6bb224563b616298ecb16b62d44a04e6f875639babcdc43b2f355f0ebe18940a51723149455833887660caba6d74d1279521e1da81db290d41564a09055244d55c6ab88938b32b236c4a04e29869238a28d1c73b234548fe161923e9f77178c7dd5385814a4e12829c93920a6488284fd09f12794a5e9309296a54f1a7c95357ad83865eb2a04c2cf281148f66e2923ca6e74dcc6614f719ee2624a8cbd1971281) (ReplayFast.packedGroup 6 0x4164b839892a1ef230c87b5059a0b22eec5978f8d2566402c6259a9b17123d14c1f9715334a02a41308fe10bda678a82cd0591272239432e88012a11416632e8937007a02a48058c4b20b224ecd47977b293258a40ae843b2a0a0b14975918d294a24f49d28f9d06fa54eaa4cc65d2016312c472962910025262b14c5e933c56a9ec558936a0b3402c82c8c4aa017402c5978f8d25666a9c80596291f124a7cd4f9aa128ca5c1cc495465926e0574a328b2f1f1a4acc5c48fcd12696a86d4f96291f122eec39888c30bd260dad53da9d253e51ec5978f8d25662e24b839892a8cb2eec7b28bbb09e251944a04f658bd26182b14d00b165e3e349599a9b2e0e624a805d00b25665c1c9475aa592722e4483f9298a0173dd48059aa52c524a7c7b28b7b2c523e245dd9aa7253e6a8499695e511ca25027b2cb8f1eca4ef2d52da9d253e3f7c5c497073549402e5c3929b253e641c5608f81251e6534557900ab5533e049475aa5a51e6534557900a9ecb5c1c9478f6532994cb60b484f1341e4cb2d50daa117126a92d51cb8935456a9eb148f891776177cc309a9eb54b4f7cd51cb852e81451e4009146ac536a6c5608f81251e6534557900ab543194435d9aa12e0e3dc4596962926796a86d2c9707251d3f7e49c8b9120fe68a2d4fda9f12695c5649c8b8f22c668a2b9ed73d33265adcb8a5189854e3a2ad4fd40f353e3e349598ac11f023dc4d4d8b89253e5d045c28aaf28a96a5614b9148b53f2cbcb83928f25663dd4d4f9a9523122cbc49d9a0f31f23f7c49e5a9fb4b22e2494d929f2e824f7c5c25a9d972224e47ba907f25316a6e7ba8b8925353f7ea208b2ca77b2e245ce93bca3136a54b83928f25663dd48c4928f1eca65328c4cb8925364a7cc83947b16f62cbc35d8651267a160c2c0889f345d3d96557900b926a2b04a078f30b52b5c1c94792b31eea2cb45978bbb1f124a6c5c49a5902a26a5449a4fbb9f6a0322d4acbbb1f1202a4d4a82611fc16a565c789391eea4a6494d916316f62e1a8d6d1ad126d5216af58892a4df49bca42569fad3e24daadcc8c72b7141ae6e4906aab2b24ccaca96a3127a24d4c5589370b0616048fd9a94ab2b19b4337959512763eec8058f652a2a39dc7849333126a462421d9a9533193d9633695150cda19bc73b8937352b22ecaf599c0a3f716c483b56a5ad4a47ea769c5812a2a57aca705491838a3bc2770ce991dc15e3e46396951e9e3c02c78d96f1df553e603f84b929b556563fc88b90e62565449b94f90e625654c78893d2f1e39d4a4854f991261ab4b51995d127963c6cae8936a9233eec44097f0aa233d249309510a9b7073ca6d5485a90a5242a5dcfb501763872aa2c2992a893eee40699f5117617a474a888f0b0257ac3e187c10cda3eec41994baa017402c49e858331e24934c4158f1a0162404782858331e21f0c3e0893d1faa53e447198831da66a547b28fdeb1e3402cc78893ca017370c6e48fa12966402cc545a639b96370cc0497d6ac27584c08a8eff1f6a698a8b7c89922dd6a667e38fcb0f9d389671281f0ac3f4b3cb0f5a97918e54aad4ac93d11c61ba49d45a938d824862d48cdd71b9e42b403c81bf22d56a3e49a80a904c259f2d46c8831fd54d2e4a08fa126956a2e49a80a92a056a2649b82950876628a8d4c03f007a46a28ecc9332a5a3ed403d91d8a0c314cc86e562b99364b3cb155a1b8ca21adcd0d4dedaf3e49b274cce99240555de5a98b55332619049f65857b0ae55dcc0e5541aa8224fab61c07f2d85379e6f38ded20c16a1e4a084b707360714c825a85926a02a47da906ea6cb3bf42c99364b50712e4d40c4f1075612a2964c4f130896246c0e98912e8a4b22d3fc07f1c3969f68219a3cb4f70e24892c46122496996d32893cb4f3664cb5b97f29c133824a3652f5927a0df497a5a77854e51f2b2cc93f054e59628d6d1ad235d69d69599707251d51be499807f06fa51ba8f6c3bb23d949169d292451df5432603f90c8b4e72414814919eb4e35a544e195b8a65724dc73b8e73115214c49955a6f8d760932862c0b3218969b6afd890120a9402e7fe915d201569ae34e821b127146061308457071213548c05a6998c224ec8b292a4a18f24e426890c6b4cf49748e059cb822a672ad32c37d32dd698e01b80c8b4c34e8c9245a5f81d65a1ad2ed52d019141c60ae9070b4b744c42789252b4b32d048c19a3eb4af641cc1f4fcda8f64ef45ce918f171d439687289ab1ff14c069808fccb4ab095c1295a538cc65bbad28cdcf1bae58dabcad7951f255cc6b7d933eb3cb67942f497db34265cc2d27d3252bf61224cca5a4d8bd2692e45d8892b4930d741ad81eab48f1cecb2a841921cd69162f496429f4f1c047d35981b3024dca9efcac1126a24cca0793dead5b24ec38288c72d596506ca08cc2aa1b1c14a865a43927e0a941fd9974ada313a422496d0a6470ed499152a3896e0e6c91452a1a5424a8cba28c6ca5075c1c9415a41abf222ec461955512764bdc75757db917617a4bed59fb8dda2194cfd56b3ad665f9ad1fcb49307151a6992888911260eaca3459779cea39e473e866d32ed68f6af5908533e95b6603f81ef285a5b627a6c7f91e995d962638ef0a67b1b2c99e4ec9927a41ec3ec8ec8a2f3476c8ad9178a8bb075ca2e5341a6825d92a90d4ff2a41)))) (q (q (ReplayFast.packedGroup 6 0x533cc725587926e177c44f859d1dbe561a903d2072b216beec488ca2b53f2d24d4f4f598d5e6432761d38920a54bbe0eb9a0f25dd6b565c89ad51271483e49f87051172483c7618f58b5f3683c1295af78cba6472d7ad0ef22c63e12a5fc9370c1e52fa877d7ff21dd6bce64d984ab5e36074b7653fb859a4fead77c89d21be2222b6ad6d52a316bb6ac88f9517316166c2c9088afa32394be85ae5927a0df403a9ae4b5af50ecd6b5ab798a66adad6ad7ff35a96baebff9206b0b3191cca0539b927e4e6cc2c5aa397066a8a946d28d09b95f36be692d0b56f624cd5b5ae98b325a7ad73c8b11132222ac3cd16530f16b9649e8299096a4852b7cc1d72d054ebe49e93af2df16b8e97692ff1df56b8696e87ceb5bf17a4bcb5481927242b4a405add895a54bad65d5f908ae6b2a8abc11522ad617649c8b9120fe6172d6ddaa11a356b6625b98fcb5af4594c25555ba0fe556ad6acb992b2341fcb73561fac3e5642799c5331e656b4e32d9678b5a31334264894a9c634984a815619926e22a4b0c93e91c623c02a70ce771cf60bc49a2931529c13a6649d86ff1d314dc603f93709f7b3ef449c51b9a2661b2c8dc59039172640ad67d45b29516b3639d92610f896b2e2f48886b5931cec96e87c6b58f22ecd095ac5ae2a2decc8359d398a6674abafd0972ebd6b0e73c8e75262a6452b15c93727d23c0429991acacd73bf4796966aa34322dc48491a0ad231744b48573dae425cf49634f8798aa3e1a819c9032065587eb0f962aa39b24fc8e989a923996b0649b889f21cd6afe26484ad3501469e45488f10fb6469ac5dc1b131756af6128898104995eae49c97ab2e115ad6b5a916512756aeeb839a59165d6ae68c198632ff542065a09080b56f612cbc4974518d16ad685697091ffa4432833c9350112013c7da80a520cd6aceae78efab563607472793dab52b0c8cd4a5aaf86f254bad56c15d04a5487e191829705e96406c808932a43b487430b921eb5573aac759921eae0f5c1cc1c97872ca64a0a9dec4cb099e513abd8cf01261e5ec2af2cf9d265b00e498e4fcda40e5b9cbf39465a0fe3cbad50d5913376332ad4fd839285e3e0294fd7fb285e3e4a7c4d5f908ba223ac09c3ad054e5072c0dd81b1c3653f27add5151eb64b74c098933087653f401e91c5022a453403c8deeaebf013c30e50c783b6431a8c6d3452b896a76d0782529f333e84d4158e3b1c624da8bdd17b27d15c167e18790b0df5d9ca3d53df928213c4d11580ba4161eb43d48f00b50713440e29a82a7fb14c49fe5499a5065feabb8c7e50f894796d3591e49e5f2e3cbfd570392721b2c8a758e788b2639ac63c297300543be49c8b9120fe6a8e5cc8f84a80b1cc4a024f819f0260e4bc3965330c54206d548b492f0e69645979862b02f24dc5969183302d6a9e7ca97ff23062cbad2bd29534ad58a67c7976725365c54b145a9b9f1e5d9c94d947b2c51589eb13893e9e636aa47985789990a5e22b76cc852dd95e166429784a543320cb7655fdabfa4a82c49d5fd18dd5236a4692a0b3a752346375277976249dabf3cbb12fcd3cd679a8b86b1bb3cd45c44f759e6a3dd2959d2b3170d5d9e9598b889f1f4acc7ba5455a8aa3e3a7c9d4551f253e56a2a8b84ae0f5c1c7ca528fae0e4a3a7c0cf811f2956f6ade893eb45b68b477e548fa91e5d9aa25d44b127569ced398940a6034c044a05245aad249129b2d7b526c954ae33286632a556766cec893ca8ef51dcc6e59159cfa64527b8c5d10d8e1ae435a51ed82b247b27d5cfab128169466ea9a509e9b3d344a052a3a546250296bd2d7126541264009048aa4723c4a9159b39d1266cacd3c1cd334d573e16395cea65339d49945987b30e2502b6dd6db128143968728940ada30decb685977901665da990c1c12641676e6e299daa6b719549ad594da0b225048058c4b2e0e4a3c959994d1ee205449e999d3165e624cd4d89352a6602a4d53908135464a7487798c72e0613c45c88727348a3cbc98d85e92ee25d0ace9d059128265347b8893504ca02a435d81512016312c0e5825309e2674c45185df0e4e24fcc1893ab264a68c449d94991272194499e85830b02437aa4cc93502a213440989a8f34815dc649f81512ee259c4268813134813dc6ca68aaf2e0e4a3c95990591282402c6258b2d1ee26a6c49a8ac1281e5154d5190ef2e062e4477689370ca21b2c99f85830b025262ca6d94d3016683c8058c4b288224f439387d50f8d6536c059059341e2abcb83928f25662d045a4994d3536402c62585830b0224d456093df35462e14877977130de510449e87d512825414393940f16825c1449e93bf273e1bc47cc5705a4d62cbc45195a2a9331c9c45195a2b0172abcb83928f25662d045a4994d353624dc596980b23066a8c5c290ef293261ba9d0c5330e921d147cc5499926a2b04a07926aaa131c8c95f5111b00e2afa82cd0591269695e94d9a56a0b3200482c91112a1269d4a4c93a1165a5c147b85499b4b25c1c9475a75b4ea2eecd4d8b891e8a60fcacf9714aa13239432e950920b22b047c0928f2566402c625949912722e44d4e918d02ba05a4d2c975ea31b44448c7575fb0162e24a3d970321dd44468058c4b20b2526447284f113024444baf9807127158a6c1f8f44b4af695c7a254998baa228c3938888a0b3) (q (ReplayFast.packedGroup 6 0x3e9e7d38efcacd74214b3558739cfe61cab25d64b1281380eacc958f1c0537e66fc8938afa3195cbe856f9adf224e29b8d371127940ce819893eb3e30e64cf859159cf26452935cf9524d56006c008938b1771104c5d5813b02624fa863d0c7127151567ca9454a3db073c8f659b39d0666caae7cdc32b9d4ca62c19328b5af6b5cd874f95ae0e3e52d76cac1165a3e045579aecaf935f24c0552eface2432ac1cc11903e95b5649f84632da93cc67989838b48322ec2f4888e9d870a3cbae5627927e550c2319627024e4f2aa04d0f90606595444e82f2a657417495555238e4e6bbac2cd0890c8a61626fcc0891bf23eb2c81d903127561ce7439872a97f52fca91932b2812653c3939b0d348a17a49928803100a24fcc1b95150c36186445988c10f8e05443ea87d325ba683c49e8ec30262134449a92d734813b0e49c86511d855026a5f9a45265650249779409126a09ac796804f297e4cac49f813108b2250432e88e523326c4491a880b31ce5454043953d2a2550262f494090b02160c49c86cb0ca252fca91889d0e4e437cae5965d2626224c30c88c120a64ddcc449388a8133cb449a804f2656502449f893932b20eaca5f9a0f04ca1c9cc13921d0f8e0b341a396cf25ba591496b9b0b29a53cb6a5f893b0e3a3cb42c18581266a5e5a796d4bf12761f948c2592d864664b2977c4f125dd59f6a59967ca43b1c9c44e89390ca2548c49e931b11ea1bc4c4f93172dee61243f087e70f061e143c385831e86487486f8f2d27264e244498eeb10914caea5f89370d76167499587270bbe5a7c308860d3382196cd8058898fa61f3a9aac8fd26a952fea5f9b0d31123d9449d973132d2160c2c08935361269f4c725969a97e6224cb4893d2e6200f47b2893b127224d4135804f36461fdc82188bb2fb657dc8139a3d0cb63d2c7fe92f92a263e7c96e81e522996c8e7b2893b12725cc4d86893f09a26c8ac72c04f127209ac49f98e5308f24e40989846b1cb6554c72596986fa5cc401e8f65127617a449c9b0d126a09ac0279b091c5265a4c7287f731fe6b1cbed889f2eba0a3c762933b341e59f2c72c939127e596409884d108c6053c0ed98e4ae6317a449b889f31c61844306888f306e200c4028739310e5cc2b2cc93f25f6596477d58898ca2622401e92e1341e56fcc3d98872b4e3ee4aa555bf926a52fc2f49837118222cc45d86110c3256fc7b2893b08c619443659a0f25c26224d869015127a23d4c0293c52a2a3d0ca4a991124c23dec3e7988f0fa203cc9c4921920a66a6489f813111fa482c43a91cca78b19442f486cb341e686cc749a992d9623f434993c4a02b17a4c1b88bb1eca24ecd079b0d06fa623c07780f12a926c240278463007a054413296d12b023e94bf584ed25f604b4aa193cb0342069cd6855bf927e56fcc44803d0ca24054af598872b4e552c49e9a0f1f45405649f94bf117660dac44c651297e24dc35d85df113e638c970933d0c226222a5fd4bf36194cd699a86130c2a4052a5fc4f1297e65e449f893525ce0eac21d94010592609aa5fd979127e24d4a5f81691ea613c4027893708b217a444f98e32bba04b413298c2abbb0eac2f48937113e638cc7c893d2a9224e432892e71df63e8403a91312bba66c47fe86cb0c12453a7a9c93b297e24e449b859d0d76177c44f98e31d363d4c39897710fca596cc029b192f3e49b42c19103338222c445f862d129a23f49a94f53927a24dc2ef837d341e526c03f8f52a97f24dc35d9979127e0eac49a92e708b204c4a5f98f92cb2174449e8e291da23bec75794870c664902a5fd979127e11641d58fef12761f94a4a89370b3a1aec44f893b297e5012cbcd979058a1174af08155007a10ec49a804f364e24e4adf9b072972644c49e95a7318257acc9d97f125ee1f1c96e914d1bf60994c7d5b07b5ee2504cbc95e1364e24e4adf8935360e4b9c16294d9051e609ad83c93d2b4e57acbf89246b2271aec1be991300f64ceac13c4f1304d6c9eaf0893535ee54144a055e1926e1aec2ce889f0bbe46ac3fb904311761834d2695e1310e196c99f5979a08665e449e837d364e24dc21d803d127624d49739b0729c21cc449d54e1aee2538449d87e52d59538677e842b29c16c1e49d87050fca6bdc4a09b07294222e4901597992764c1c821926ca9435284cbc5b27b14e24eac60d72b2fe26302d92ce81330163c649e837d1f4263c2d91c93903ae24fc098825f08c60544027977b1f7e6554c725b21aa6e03dcaac5aa59eea6a9276dcedb10915a2e557969cad6f2abc8515b17b62e612ac62d8c51f394f669ec96b72d156c7ed0982f2b63b0ed4ba55b0f98be24eca1d9b0eb637521c77d525f8e7e497ad8cc73130e9491e2f49246b62f3e14b7f585798aa31a4c2b56b59bb2375cb744e819cfe3a04b5a5b159d0e3a24b5a5b139b9e3744b745b11927e25048cd92672bf65552d87d84b21fe6adad83db07361b250432e8ff0a22b4454138568bad1652a2a91c7db2a4563d62b2855131e96c2e09398e6b60f072cd835b0982a65e02c02c6bd1136560ad83db071266601449a5b07926e1aec2ce889f297d4dd69ba893ab60b4224ac952f3807a0df414c92f3133a5d22d81c90f0ad2543290cc6b70d8a1a3490c5b018b024c42bb8c5812ee16bfe992880120a96bf640095aeb1cb) (ReplayFast.packedGroup 6 0x49f4903941f28a9415e44f85d5111d5b2ea9392b9215234a2abfd0392afd3f9e96892d2a4fb56447c4592fab2664bcac2927d25993e265c78b9912725b9c95d8fccb5774a3cd5d543f928224148cd559d807a5672c2cd8dd28f5611ec23894110022394c2c8151233250fc0548934a853227ca14579daa4e5e72965d92f1a3634b46a19073206a3e2c8908d3d25a64b2cc1e59b9aac61ba4cdc571b86525c6a880c8012e1552fed2382eeb0b36164a5f97bb2202097c7f05101b08e24e44a0890522015f5649a8ac1281e5152830d3450532167447298d4b0b305ac0b48937308e2504af6c8011fe257b4b8552df9282203496f5945926e6514ca098590c964182d76cf8b20694ade6a492b6a45b12bc90050e987a243a2bd8c59d113e5ec2ce7c90f339d667e44f999ea98f476cacb94c6a2df02a47fd542fa85e5c1a88ccd492231576e86d95dab47748f4b2c590da0123182a18c80328614c4e8909312b59f5fecd67929eadc74fb4cc096e2b0df0c941bc82fa9ef3345c9e4521d998a4e1a989db1126256c2ec1e80ff2a6d643e992970ab08f52fc49a82650152611c7ee50e987964522c23d4bf126a504c49b984721d213c40b5990f1896059c0b19b0b19ae4584657921d15822cb47c09aa9177645948058f7912722e44c37983f291a643439887370e723184b7f95bb255268ec8b795fb1a9245846578937126a503c2ce889f21521fdc447884f1096349c879922d1932612c9c395d51e524ad491a90351e5a44646a0985f2b2632dc6519aed2fa945bec868f7902d61cec90e94bf12726a3cd8590e909d213c4c238935009e504c49b80a90b3a227c3fb888f22de3e2445b95b51fce5b2c82b91a32fba03bc0688f9d277a5be2adac7d70d8656d2c86d4bf126a504c49b984721d213c40b5889f321948b67d08e2924593de6a5f8935282624dc44f921d297e3de4d4790e9308e6c2c4878935282624dca0584f102d6013cc8695eb26b615a43e18fdb0f1e1e7c3cd990d0e76243c3fb98cd1f125844a7a97dcb21f228c393990e9ef352fc49a9413126e227ca5f8935282643a4c239b0b121e24dca05816b09e2643439b87392bd65ed49ad85690f863de4b088fdb0f3e1e6cc66c9370b3a1fdc74d888f22de1b0436198cca1d352fc49a826501523f92d1dc8e9101a5994d1d5057926a099482b917f24c243a27f3cfe7126d611e49a921d297e09940548fdd02c6059cc2394bf126a02a449f9413126e227c1328fdd02ce05ac7769ae7264a62b2d73c889315a4bec782987ab08f24fc49c98472cb162b6a5f893528266c2c90e80a9127e3bb41328fe51fba05acc569ae718c245946f894bf126a02a490e893f361623d41328fe509d213b4c78804f0faa66dcc4f86f124c2512482b907d01de589c803832735a137c6625900b254a5f4468b9161195e059c0b184e909da352466b81cb1a522b04d548b2d1f025d9ca078bbb155e37c47ca9741307e5bfcadd92a92b424ad491a90351e5a44646a0972d2baa4e1cc2592a119325f5425c8fa1320a5572c56d21d297e24d413280a9127e3f740b38163315a24e425b839b361605ac7f284e909da072c776846331e2013ca0997d135ce41a4b6a873b315245fca888ff91bea6acc15390991d16488c9b698bd2369544625b816702c613a427681cb08c624d40278265015257ec2429511247e5254bf094831d1601ccc5e98391f3962a649f839b09d213b405480d12c4e121491f98a929055b5649f839b01523decc2796712daa121491f9483315203447f45069927e0e6c23198f1126a013c13280a920ae6444a5a906901da03bcb1382a7054a6b44a419011064e10fcc575ae7926e227c2ce87e50e621f3cc1b9ae70fae22fc3a899331fcf44fc3608fe7235537c62318935009e09940548d391a76550c207917f227637c46fd9ab31fee3e748c458ad927e0e6c2319a43335a62b290ec935297e48742789413126e591449d59cf8e0a1f94ce7521da97e24d405482651fc963c649a80a9070e03c482b5b0bb6163bb449a5b0ba97e6c2c49a9807126a24f4d858e2902c6059cc78537dabd64df2d85c935297e09940548fdd297e24d4a09893712726c2ca05889f02d6058c0b3990d2bd63c14c785b0ba97e6c2c4c78935243a24fc49e826501523f74aa494832c7a24f4a5f826501523f74aa4948306fa059c0b18fa128264dc4231804f126e5fac7f482d105ba0344b229082a66b609cc015b0ba97e24d405482651fc94876a5f893504ca02a490e8fdcac8b1754c30521d927605acc30582786da0dc44a556cb8f2e1e4493096cab5b734a449f8d411a8634e469d93d71a5a103cd6d58ada0ce596297bd2f7315a3bfac44d68f1e415b2e7fe96caa85f50bcd1f53779e5a40d2989cf2d1f215976c43954b2bd53a0665b8e812ff13cc67c0942f1e614ade91a8d411f224464796553d9a3654f2d74cc5f12764a9487f948cb0b324dc844985935d1416e665905aaf0f2d24bc352d3a5a634fa7becf7d256d572e7be8d32aa4f549c95b553daa4e34ca94dccbd19a14ab665d92aca53332ec6685295a52a4a627c7cf8f25353dd67ba929ab1cf4a5494d52bd9ae64af2839cd7320e53e2e6b98f8aa46b35d495e5b119aea41ca796cd751f153b963e28ee50f8d4646a7f91909eb73d6c49b5409861a50228eccdc723b1))) (q (ReplayFast.packedGroup 6 0x4df27b7ccaf1edd50169c38e5722c250127b7d81d1cae32dc7b754019a2e476297ed5d525f9459e64c9166a5171f9c9455013a026217a901d38722a14bf67949014ab5356a47fb8fa125f95ab649d87e52d5943fe62f893b2dda4aa487f93daaa7b549ca9e9202a56f575465b8f292b264ad4c2f92b69fcf4f249668fe7229d6ca695a95d536514546ad095d532253ee649d8c5f1f724544a005b2b9a2e42a4a939b29ae5a480e91a98d71dc33cb481a5b279a2e42a4d934ed1ab96345c85496cb1da1483e9078ee0a94322ec3fb9056a3b36bc4add95e12b42326c95a916123b15386aea8cb71e525382d76cd172152549ca9e9aeca9c3564c80a4ed1b1ae4b5476858fb9f0e6beabf8c3c3079e464ac60d1612e813a6674c8f00b2275cb4a939aeca2cf459c742992eb0af317cc2b5aeda57a635cd765167993224f4ac99167325f317cc97893aa9734b3479692d12b96635ad83cf8735f632dacf3c7bd2b093e0e9478f312ece51ec5c88f83236a43bccf38f84b64f4f2469e914ea8f31e7c3cd955128f1453e95c9119229d65e67949978abc36bc4bfc97851cae4ddaa02cc9b2ff141160e284d1208a0d24c544ed1a51234f47b69034a29f3db49449034b36305acb858936b187437c83a55dd9a7a4482bc2ccaf2f093d4ed759464a0eb562483a5401b1e63de2cbcd2b9256d3de6c49984b270e575479491bb2ff232dcac9985f257248d47bc8f90a5773e1495d9464a6ef5684aea9376a78b5754cd49015b0be4ae491a90351ef33cb4c6b8f79223147669c392352baa476481a5aa796f66a9c7e65377ae5a549ccce98d726ed4766b9698d71e59561665b929b2baa5cb4b6592351f223cb4c6b91192ab256149e44dd59baa37148ec502f928239d4817542fa51e50bcd5d5a9fa1026aa4d4f50739a8641cad88cd43362144666a19118a243350c890599d9a826c42c6bcd4122314ab668e8d2ca5ab346c96a589398aa624a7b6cd491ed948d66a49234a57b352495e52899a924a22addd5bb25595e16bc292aca0bb417495652a9ab764aa2b76d78525514aaeadd92aaae835e149554f959f2a5d02bffd7ff2e816246c4896eca4fb6244652581db03a3292cc5d98b126562bec3d98aeb54f6a9c93e536b8ca24daad39da731281502ea0598d6a8eb51d4cce58a9b1522502d26c7f734994a8695089369bcf379c49d4ed3aaea3b4ab35d5892cd554c6a059530b64713c4d9158f1b1e22502b71d6e3128159ee2f4967ab21f0eacc87529fa53e5e52c17c1d3305d56d645095b4b54f3cc4d534fb9a53a6ba2adfd83f34ae6ba299dc8df11f22372b80c8c12e013b16b2a82f4b0d312e4c34834922a54c4e39b9a26a96f52dc77f4eaf88c604c4a418eaeb4a720142d79a52b2a362f4ca8811503e143161a490c4af2324f447a9790a7cb34a468e8d2d1a864f949895ac79a76556441093a89e9740a4cd15075a0ea3bf2d91c3ab326563964618f3d2e854e362298341271950961d59424b4fb0a5cbc150f196a62d548e390f0b2d3250446f88f923395cc61538efaa68346e49a05b01912a6c02c13d82723d56c064599484a3a7474c72591eaaf57373cbd55335852a4cd287bdad7356e318487b8c4aad3f51f4cf8579787960be2a1fc94111d2195ca1f599db33a47e2971c72d25c548763c28caf243958f6ac69924a313250448286572fc137eebf790a2a2f718b4318917a9e633cc4d5d5933858a50929cdd39b127d5616ac29592b15f4b8486f9a2ca31b463477d50119002653a9fac9390d9624fc3fb85e927e93de6abf8f78a0eb16bc83a57e192825f848cf5839928220048cf5a4d913a69328e5c125239566564a089010ff2238ccca52cba59a4b2abf0c9eb233549de94797072ece3e54ba0983f356e612c93b9934a36b3e545cc569b8bca5a6ac9cd593327266a29b6c5b5118e18a29fac93f11764fd284cc9390ace1a44ab8536b921e16d4365936aaa233cf4b2158a9a5f6682ab6ad57f1a2d41a63fb9a40b3534b3ccd44e579cae4a6a8e5c11523955bd6d0796f4a78f69ac9e3555dab125c0a950cb2f1f2a2dec93e58cda4f66332b13cf9b223563c6337919e9be3373c6e894f6b56b6ad449c505392723bf4ac485af20a562b6694972ca71b0fdc21f938cb5cf24ec15382c31d155dfe7fb977eb40b24ecd028efeb247648c49d54b5927624d40279911296a633aa7ad60b2b913f365bd8b2d2e0e2e0c49b94551f065b9c93d8b7b1f9a5b9cc66d3b327b16c96d899b24a81710d4162829706460be2c2ac5ed0bd261526f3c935008a379c841545b8ad24642817ce790cd240ba820d04112815efe5bd97bf2d6a6c4cb74926928b547268b491c8a9332d04a4c57cdb5920bbaa2dd45b22355eae49c8261037e37546eb958d12f65eaab71c80d33fa67d4cff95ea9f132decd5d8b83168224dc59792831f116b6eac99adb1a364c4c69696e325a66c4cbe656c78d961fdc983952b1d8d49deb5a9b152fdd51967c2946524ed526649b8b2d23065262c2bd85719456ac6d588ca2a27324e40df9138b4e3230c2ea9a70a77b14d42da95b9277a17b4b6353bd918e16d480f561d913e5872972d2e511b95f764009056a7371fe49cd51a3868e0d24a3e5a739e4269cabcecd412f39572e68e95cab5b735048549adaa40f230c40087312047227c811527d9f12) (q (ReplayFast.packedGroup 6 0x675449f8d2932662cb47c69283155e6964d9997ff307e5bfcc25932b2b4232bc9c395d52e5a4ae49f28b8f334a24d29f2cd171a52335c6308c4b25066cccbff983f2dfe612c8b093872baa5cb48b197e32dce4f6cbfc8cb72b264f9496892cd30b649d4b9059d5927a23d42ce889f2862611c97095b52e0217542da99d511761fdc81f86ef108a24d47e9886310c23f1c89f8fcb0f9642e42ac93c2a4a324f4c2390711896402c77491652866318495291632306458464c894109e22eec66b8b4124a224f4ada98472e0217544a084f1121e16d445d903f126a02a47f2913333a257bc7a786252c22159c31887e12d1a4fa49c490872f91494649f8d29326640e45968caf1f1a4a0cc799a5931ba5ffcc1f96ff30964e1caea8f29256a41045c797e32dce4f6cbfc8cb72b26617c9f292d1259a616cb908aaf24eb24d4560940f24e950cec238ee9128213c4a1985d534e2462cc99925103962502928cfe522664fbc3f2893d26a63f0c486907924a21d4c9974ee99dd224dc4a084f1286644b2774cee91272669449a56959276611cb4a893903ae1f9449e87051e9e3f0c92d879521a63ec449a8ffd11f6242413096f92a36407c31290970c6218b4d428fc71e224ec4bc74ee9927624f44a084f1308e50cccd985d52e02230cd3881cb0b3a23d444f92530492106c2178fe52266554c9288f011f8618c42ac91af007e51d2928c93d11ea1674cd987e526a647f47808fc311fa67ac2ac81e71f8a49443e887d71dd2662cbd74ec7af0224d2836cfc11bdd69be74290a6a0e31c9c8388937128213c4d375071a0e224f483693df1d8e24fa836c94120e224f48369375058a24e4838893d128213c421a93fb0baa24fc2da88bb35ca228c74987f727e6243ca8496732e9d41b683688a912821fdccfd8939368622a4278950927e65d3a836c93f344a0eacaf35ae5927a250414c84f102e205bc7d09ae520da5764afd9620a6eb2504838893d26ea24fcd1283ab2bcd4dd649c893b36064dd4b5690852b561cf492a5071928241c427899b4a0e32504838893922c62e3c9b386f111ea345c4a08bbb308e2d048c1964f0b3a22a449f883f21164094d918885165a4dec7c69a5936664a0cd6296292fc660fcb7395fd308e24fc4a09b2322ca34a45dd8cd7126a5adc054989322c266dc9ab8c6128b246ecd7898c1195e4e1cad095d5256a5cb4cce90351e5a57749e49593196e5fe4af38c98a04b468c49d5071926e13c4da5912c9feb24ec4548ff49fa702a427881cb24a54f0e74693c29feb3fd47e99810a6cf25041d087d509e24d9ca0687cf126a41c48128261126e3f542f6817102de3c6c91293a111463ccc9b0906311da5a329b3c941086a1f54a06893526ce50941629a5b27f63b1c49f5425a34624ea9fdc941074213c49fd9422a6cf1f54a06894109e224d49b39a5b0baa50940e6925311463ccc33986710cea4fac7e2542592821f54a06893526ce696c162894109e224e41d087d511463b1c49f94251e66072c25b8fe533d644cc84c934f2699696e16283a1086a13c449b815d34b610c41488ecaa0a3675c8715a5baef6696a9b3d1a3127560462999810a0bf1754451905f26ce414444554e1a1464e1cc7d94e0a6ef3264d5b8e8120ba4dda740cc99356e4f6c64c893d270e4a6474090a6a6f724dc299862f26f66362da7d8632fcd4146afc9012b37f5e14bfc99bea02755bca8c59bf9cae4542c6cd8d9126d4d5649c982126aa687ac57c9390d96194449b93110b02160c2f498e3338262bc30399beab836aec5a0949323696a4e3649a92ad6f24dc8c189351582503cb5b5945926e4224ca288712b814ff645d97d89d8f1fdca6851a38fca1c743ea87ceb0d325040e59b07068e61a2d82cd172b42395cac28cb725fa3a1473f9b04abcf250427895e70396468acdad5ff12694f7e4a083ab27bd4ffe99f93ff0b023c862c18f20a83f2b048408b412d3a46d68da941f2fc55e56ccb9794aa1322743fb99092a1169be4a09a2534dd6c1e4a084b90396454a7c8d3872baa5cb495c92351f223cb4c6b91192aee6c1c9e455099272611c45d87f70b6a542448789350152581c7b999b5039a3b1ad83d5932ff66c1ab5bcb8f12722d0459696b6b4df072c92958d98a666362bdac7d520c54fce49c85671d0e39fc2da9509121e4dac49a95ef213202a49f981cd2f6a69bc9fe535791ea1f5437893569fab09840eb902534de3cdc9f555b9b34a24d2b3fcfcb2c213dce2f68f729d27611c749967f33693cce7998936a07f1b2481f59ab8b6a24143f299ab118e1c14d8195b91faa404a8d1d1a304914fee4a0817102de3e849fd9050b69b42045a08937165a460cc3197e2a8a30b2c1649b4b274a5142da5c0a912696d268b0943cb68f02a449a5b45865e4752d4ec15d35396d0e43395c0a6ff3e849bf5adba1126b6ad83d721360d6d060ae9606b67f250448187f9113e5824b059838b67b5fbc9395b3badaa4f22d3cd6e734f25f9ad9cd589302a3bf27badb331ee96cde79a8f74b66b63747ba5b33a85e6372d98da9f31b96cbea078932b3630544cd8560184ce13b4d079600b65b564ccbc57e7b5d63cbeac88f2f2fcd4df6b5a9b1324d1459e0e5955eb2f35754c2f9978a5373264c2b8cb72536459c97e5ab1b56232dacfec89f0fee6724cfe99ff0e6e) (ReplayFast.packedGroup 6 0x40d4796807f097251bc7eb934931ae4534c598e0f2e5a0ba49008d172a860f4abf1c1cb12816cb67e9964512754d4e3f29352b3034b5cc27983d33026cb2747c03d1f4a3a3a8b1c8a32009486e2b3921aac5358a48b18b911776611c5a089351582503c84097e3158242045a0918335aa2abcb4e57e3965e4a0cb598aaf2369458e5dd9163165a3e34b149847168224dc8c19a3f35366374a3d8fd3127a4a0c5c897e335ea57f45578939333e34a48b08c99126a2b0493a940f2e7a69f48b189371fa65912d3ec93b18c24594d6b91bb26565fe4a1e893d22c2335c97e9593195e32da8b1c03d127a4584b14893919323f4c5dd8941308e2d0449a8ac101520984c509aa921026cc47ee84ed09d251ecd4d85ed307e6184afe893b18c24594d479ad722c624f48b08c9917762b04d549629308e4204d4d8b41366251ecc1f95fd1fa624d40548941127209847ee85ed30c23184d6b932b12766a3c8b2940f11ea2e4466b9a7d088e55fc49e916119322eec5609aa92c52611c8409a9b16826cc4a3d983f2bfa3f4c49a80a9128224e41308fdd0bda61846309ad7265624ecd479165281e2e4466b88bb333e4ff4d098b2f18966a549ed94a92ff22abca1e92c72baa3ca4c2d92cf2b263df491a9035195e52e2d3ecd29195e4e1c97e9593155e69f465b8b2f2ff24f6c8dd8c4b258e4d5cc1051639a2e458c9958cd72b42618449d916518c242a49fe8c4b27b65fe4a1e95d52a7a564c6578cb6a2c724fc6948caf365234e4aac95430ab21e849ee91daab231cecd4a5b4d972224e4da69590b6674f6cd995791927a44f48ed92dd2f2158a649e98471fa623d4b148937007a2cbc8b18bbb168224d4560940f01522abc8e196e7326a507c5a9939f277e2e3c7e197b530aa59c4c038ec930c26084a548177268a24ec2ac832327ba0bba8e1c9411fa6611c8e184e909da3dcc49a80a92c5224dc01e8b2f17764c6c65789412386263c7b98d29126a02a4a078ac1308e2d04b148b2f1f1a3f4c49e92832f0e63748b09701126e00f464c8bbb19ae1cc43f2979f31ca468cc3098750f9e2abc32a8c4b0bda4b743eb8f9520160944a55983f22660984afe9ab7171e4d54c7994e0a63732bc49d916518c234a449f8935281e2b045a08f8d127a4a0cbc39b3531ba458447a91631932250466b8aaf1f2a60fc7a295fd35ae63cc9c392fd2b2632dcbfc93db2376312cb90872726ae1bc498d8e8522e64c5c8b685eb0f3a53fc07880eb01da5d0cbc6907d364257e493a992336522e3ccd68d16a38724d4a07984722c62eec4a095ff171e470c5dd9847168258a45978f8d1fa624f4941978731ba250449a95ff2e2a60fc5c79a751ee634a449f940f1582458464c8cd72bfa32bcc798aaf1f2224ec63091651ef25adc8518d172aee6ca27c8cfd31282072c7c84f73926a02a449e8fd3308e5c0447a9629126e00f44a088bb0b6a243c3fb98971ee663fcd069a0111365d0cc1b855526b61cec3e094751dba1e84bbe51c3adce2abca0f577d8f361e7c89f86c92ef93ee6ccb9454b3cf32647bc8cc52b423264d6b893d23763de4bfc99e719853e46c309b4b268d3a1644e931b2b45561664c983f361e24f4c2b95851d0a39fc8538f911f72312a774d86112756ca666b92a535ae41749c39b28af6b5ed449e5b33aff23dd2b14d62912693dd666b932b287a6ca2b14d84716823f4cb148aaf1eea6cccd5d964518c2667c694889f0b3a4b8449e88f522c25c0477491652b6a17548c18c991776335cd47969d2ffe60fc7a29a6934fa345ca1891c3195e63ccad092b5246a40d479698d72e5a57549c3984b2dfe312c98b974d309219dc3ce917b1d1a67e28e1c0a9307a55642ac87a127ba613ad3ecbbb23062abcd99969d2ffe60fcd478ac1127e25042688d29127a4584054940f22ca326466b839b2ade32bcc798e3118965bfcc25938725fa564c65b97f927b664d4596803d088e601c0bc9a7d2dc2470c9a29782b4fb111c0769a7d1f6966f647e99bcac532eecc238b411fa62abcd999715307e59146308ee922ca6aec9479629254a2e3cccf8d29127a4584a0791631932335ca0f96e735ae4cac82f9163308e503c5c78aaf283e5b9cb228c61113e24f447a9701015256d42ea93db18964c5cba69005227a1e6c3ce917b1166554407993893525417ebfc943d25fa564c6578cb6ad6f55fc5dd984716822b04d989715307e4204d549629127a23d48b080a919323f4c4a08cd72bfa63cc7bc9ad7270e65e4ac98cb72ff24f6c62596b7262e00f422394ff1fe644f4a4482e501d65e0a718c727313e38c482f51c981da470ac86ccd72bfa6432af4c633293e57a48e4590db1e6568495a9235206a3cb4c6b972d2baa4e1cd5b990d35ad624e66b989330964cacad092b5246a40d479698d72e5a5754a1e97f931f646ecc86d90d189569be77d95432a393e4664c893d31f63e44d3795849dd33f4cb22893ab6535684d944fd3928213c47e983b907763ba449c81d70852586a774c9411fa63ba421483b90776430c2788ec722620922774c9411fa60eac8c5893a9fa73f4cd1295e6a38700e419491c29fa725047e989411dd2515c49a4fd3926e3f4c49a545789e224e40eb94569dd3611c8c18ee922ca24f48b08c9920e2312c805894109e22eec66b8b412866318495292511a2e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ec4d96893504c23a5c7e985e91282075ca188e751cf239f47d99325321e57d498f93650e763c9c49d889f267e3efc30392fb284e638a7d9d4310b263f4c32c86bb1f6224d40549587365a250474b84d10bd2075c49e88f51eca4b8440296c9113e24ec9138f27235265f4a6f95551f6e3eca99fc805204d50c6d9689411d2e13447e985e903ae24f4a18839b1d3e643aa18cfd30d7624f47d889350152561cd9689411d2e13442f481d7286224f47d89b2d126a0984054958712823a5c2688fd3267e57e4461893b351e66b4d2190131c623e747da80392a0645fc7fe8089246657ac7bd911f26394cfe7e9893d365a3a5cac38941245a1aec7d8893504c202a426885e903ae4cfc7e98fb10bd2160c2c09887344d4cfeb2d92471276489cd478f9d306e1ce439b95eb2df648cc99f8ffd237245fc07680f101de3ed48099169054a0a5c85d543191ea3d9444f859d127646a4a189a8f2a2a491c9138e9f306e1f1cc7495f925ba6a2cc918eff05860b1caaa812f25fe3bea74fc89f11ea1674a1895150d761ce4af596fb24663a7c99f8ffd1f6646e288fcff70612447ab7ccf7b309d3ec649a9b2d12823a5c2688fd30bd2075c49e84f1075654147d889370d765be473c86590b2666e4d9689411d2e13c4268900eb3734b8440296c933723c9c2ac8f7eadf33f4c49a9b2d1282541449b86bb03ae3a5c26883ab127a13c47d895870bd25be474b9b2d128213c4268900eadf3227c2ce98e3286218cc93695151276491c1628457351e47249139922ab0f3f4c8219b2d126a09847e9893d0bd2561ccb2893b351e683c45d89411d2e13440eb9837342657ac91995a71ffa45fcb7c923901da648aac3c941365a075c74b84d1075624f42788fb111763f4c49a9505126e1aecac38fd3127a6cb474b89410756075c27889352a0a24dca68826109a248a47e7922d2aa612acb4a99f1351e58c48c082c5086a0984aba97cb1da654549a28f0922925a7cc628df8ac63596cb18812907fa3efcd3b9680ad2b3a5c4a083ab09e222ec7e985e912765a54355965aab0f1fdc82197a33406561cc439ad2ac630b1421a9a952c6254c2897d12f0f8d3a5e74b893d1fa624fcbd88e01127624dc01e88bb0bd261cc47a98050fee410cd09983734026464d0695eb28ea3a7c91958739fa624f449f97b11c0224ecc39928b126e00f445d85e911ea60143fb90433426625cc1b9a0d2bee5becaf586b524663a7c35b947928e961ce2c18581208668f2be6c03d088e6a5414b97cc9c0317a4cb24e97af6224dc4a09b2d2a0a24d2897d2dd295642d2bd8c93f2f62667acb2d9652cb55ec649a9b2d127a25047e986bb127e22ec2f4950511ea5e9c44f87f720861674bd194851d36621cc7a97b0a9a35344aba9848aaa7611c7e985d10d966cb449e88bb2aa644bc74b90971f86243c9b589352c221bec13092611c016cb649e8fd3127219443659b2d126e174435d88f50b3a61cc98892e1113e160c2c098872a2a638c86f86e91e863b6c9f4522d87061114274922c9dc34f24cce95dd1dc16cb649a8fd3365a17a401e8939127a02a447a980525c23d9449d97772b4e5c04c3d974311664284a8a9a1b0f8e3b9489f9a9925ba4e2476488fd268a482cbae882121cd42864599701127a601447a97910dd203cc764955121424862d17c5830b0268bad96c93925c23f4c49e8941365a6c8c6f6893ab17f4c44c5f9308b65b611c7e989390ca224fc48793f49fa7611c7e99b2d126e59146308bbb366a2d045968f8d230668fcc6e947b307e2b04da6943b172224e449d9a8f126a4594d4d92a5113e17547749629344a335c65789411c52503c49f954922ca34a41be8aaf309e4b1cc1e9b3123765002d96d629344a5102774cfd312826cd449c9629126a667c49b81d70152098471482510bda3ba4974c7f706fa55a47619908a6f324dcab4803d11761fdcc3693793426683484b92e92a713ee67dc96e6b66b58a4d9a8937315624d2d98c93f09a20e6c76799ad202654747ce95f91fee3bec802946cb66b2eecc238b4115824204d9a918336623f4cd968aaf2d3a5ffcc1f8f452c8a69a44a09629333e24fc49d954922ca318427484ed131e24d4a078caf344a17541be9b1d165a64d4a1d93c51fa66cb4b228935128258a42ea999f127e68944c79b1d06fa5c0444f859d214600fc8d490d7235e1b043188fd70cee03cc31788f51f8647f43778781337a3f1a851c07f23b94f1664d9ad72b764f148518b8f1c5251bc7eb92fb34dd4f16b228c612e02667c694889f0b3a175466b91bb280a5fe4aea8f2925fa4f1465b985b2b26469cc6c9944b63b0df4c2792d71276552401e977b1f4a4b64bf595691ca203540699b1d1f3a68aca695b2d97762b045579847168224d4a0791832c523f4cccf9a25128224fcd9695492fc63a3c596993521026cc4b4e97ff307e335c8b29a752bfa5914630943b195e34a444f859d0baa0df4aff92d7049a613c5c7983d04ce095c85191bb35e25e14a0295d51e5265e495a9235206a3cb4c6b972d1a2e12d41cd93e1232648a42649981289e0df496b984f1d9e50641ae803f23fe46bc07895e8b303326cbfc998133524decc2d4f1f80ea3c7c06780c8b30357547948bbb15822abc49a940f326a0df44a092d70492613ccc0983d196e4ad4c7d92351896) (ReplayFast.packedGroup 6 0x62fe49f812929ce3cec71191c0a5bf515c82c9587127624d40549825b0c25f442f69824a8af561c82c97d128ae24d2c23ce3505225712b6bd6d72eb94166ac38bbb20b2611c5a092df1a5262fc49e8c9911d250fc7f68939172257b401e8ff12b0e2004cd34ff19a2e3fc4400945332d207343308feb155e23fc49a8ac135765a74a0780a904c25c44c2c91b504a26624873983f2d66450462595fd127631848b29a8f243a34ecaac882b0f423b22cd3d587317e24f4a1f8939126a098405499a7351e6a3496f893f2bda00f447496db250e06fc7f590e704a217b444395f9127a50fc49c92df10723b243c287cf25ba613cbae83c1202548765a08ac121026164c1f916119ae5bfcc25932b2b42644caea921d287a1f3cbfc8aaf0fae1f449ed969d343e6b52d46d9a72bda561cc5f893d287e24e447492df127e6a3449a9a8f01525c4497081cd2799669eaf6803d2b0e62fc49e943f127223a449d87312cc65eec7ab893525ba09847f999a725ba24f449d99b72f761f943988447007a514476b917928ea4d749dd55edab0e24dc2ea95ed126a62fc49e943f127209840548ff1039a6af2970c93f0732115cab790132a0649847bd989f2a61462631991c89fb33f648d558bfab0e0df4c5f8ff110022394a299189039a197c33095fb127257ac97096832e2224d2b41d0e72eba0a541478935351e02a4bbd93a52ad201d4044968321954b86ac38ff1231224e40e689370baa57b449a80a904c26af29efd2f30e4e6622cdfd84b337d410ed789785280a4542c5fd8bf2086561c49a893b0fca1cc43e28261334d62fe8c48938b34f3fc4400865f0cc24504cd35043a086669449a5043a31224e2c67c129319d3f4e054984eb05b24dc4528631235d4e969d2982cb58f45249a293a8b27f60f4c9f9ac6ab0f561c1be8fd3128224d40549043317e55242f493df1eca4b8449c81d704c238a4d47974b126a561cc5f904325c224e44a08e2927be3f4c2f4954901520df435d999f0b3a227c8d49a2309da13a4121978125f63beca8e954323b5688e44f859d0d7625042688e2903ae17a4d1198a922866bfcc878f032356409c39b96fb0c16181c98c988726215d2e49b803d2ef655a497d8efb2e96431c7ce984f25b2534c06680d134554b867e99587126a410cc5f984727be3d942f489412a9202a41be865125c268bc49b803d2da25decb67988f2e26542c7d28fa32fd64bec0778ec32ad25974ba598371f3a534c15295812bf213b4aa19335239a110cbad558181de03c4054894120aa1324ac0916901a603548d85a2f8d96194444f9a2f26213a6e767951ca7bf3f4cac39043317e17a44a093df364624e449b86510d961aec2ce889f26224b8474d9887315d62fe49d8fd30bd2618449d873111863f4c82189350152561c1be93df1272194436592e1317e24dc01e843b02ba6574b67971330366a243f2976b2ee255b492f95d2a08724d4ac3837d1fa6250449f90430bd222ecbbb8e29351e69b4ccf87f7348a6684d0989372fb66794caf92e92946628ad36d043126a5ddcac389411c52075c49f88bb1fa617a427895472a0a430449b9a6d0d7616747f187f72f46680c44f97a72ce6621cc7a93d0aeef5ddc7e94ec38d9617a41be99a11d864de2bbbd84712721b2c49f85e9272a16d4bbb890f26d65ca437d920cad5b250471490c103ae13c49648dcd2691551e0259546a08724fc7e99043308e24fc49d88c7126a561c7e989410e625ab43f2870532065dc484b9a3d210a3bf4aa384f1286e483c80d8e29218269b2a1bc93b0fca24fc46389392eee5854a1b85b5339a5cacd4b85672e523a62d5cc937165a6ae2d96d0c71df5561eac39b2d12823a5c2688fd30bd2075c49a8261286224dc6f495f9118624ecbbd994d1e0e196497096c91e4e3efc97d8efb054e488aca6cfd312826cb474b9587286237a4afc9847118666b468b8c61329a24ec8b292a5126e24d4bbd9a8f007a2cbc7d88ac10152503c6949679300a4bec980893d11ea54543748f431d921e0c3e792dd25fd4c063e392dd25fd601649e8fd3308e6cb4ac38d29158224d4a078fb1286224dc59789411d2e37a4afc88c3335a345c630994d127645949529a8f2cf2601447a88c1116600f405484d10bd2075cbc898491dca1f1cc7492dd3516476c8ee93010252489c8e79a1b271250d4aa8936f12994c0607780f112765dec01e894109a23e747da9923054a55541619975025e391477d82ef1be6112498084ed22e15e4649e88f50b061604a8a95a30dd23d0cbc88ec9292a53249da87831c323bfc3e78e4525ba5d72cd6c937126a24ecbbd9a8f04c202a4268839b2ec6690c80999ad1f6a0ca4022917f35ce4a4a6f4d431126e00f4597893d1f626cb449a82610152503c56095871a52250474b84d1308e3f4c2f481d7329a37a4a188937007a3ec4d96893504c202a4ac38fd312825d8c2238f831fa63ec42f498609f0724ecd4799ad2ef63e747c1873b0e4e452490f82911f6a619477d4f838bd260da6f4cd1711ea3d94c1b893b18c21cec39387390e6e4594d47977b2df64a94b3c8f0725c22014b649a0d1e4e3efc97d8efb244e3e748a482f3268a0a2c96e8de8acf31cdc39c96fb0e4e312c7b28c61127a458464c8b41310e57ac55795a72cf22e447c198212ab2523cd5b9b32a863)) (q (ReplayFast.packedGroup 6 0x561ca429b0d341e24fc32e92eb2fa224e413081d727be6bf424b92fb2486022405d917eb5fb4f7c96e837d2b0e6bf4be88939263e52142f49b0d11d21974a039987007a542c4009a8f25d6075c49f96cd20223d9449a9a0f244e5e4432e88e910025b347b286bb2092656c2ce8edf2bf21cec74f93af32464e5ca745791af221cec39c873721663c2c6e995031f6e3e7c7e29977310d42ce400893f1dfe648c152965f21655e46ac39485361a197497597d11272075c49f88e910025b3498f8935244e4f7c1be85e9280e661c01e950b351e09847b29a0f35965af47bd97913516512c78392651f523fda9efd587290a6c3432e92eb2fa224e40eb893511d2200449f96cd330e00f498f950b20223d94bbd9a0f27be125cbd692faa7bf52acc2785e9127e489c7ce8eff27be1ceccc29562a7bf24fc1529acb21ce4744722975cb5fb6c34ac3948535fa4f7cad795a71e42206c35495eb2d794f7ea429b0d35fa4b74ac397b307064f7c49f988d330e4c7c49a977b11d2683c32e893904c252b4d47956f1fda075ccd6846108a2266c8bb9847248a02247df95b722fe0f5ccb3949f1cc2631ad7ed587361a6bf4a42931f341e661c01e9b0d1fe624fcac3988d126a23a432e94ad2ade6a3cba45afdb5fa24e2ba4cf9d127e613c8ee95191d9e3bfc4cd8297318e5d241af989ca7bf661c223893f290a561cd86988d126a00f498f950b11d2683c32e86bb1e4224e49ef9a8f295a4ffcab792dd1f3a3fb471890570e76487c8a48fb72db94ffeac39485127e6c34c46893511d24c7cd079987007a1974d4794ad2ade613c7ce893f311a546477f95f9052e4ffcba44feda5ba5ecc7ce8fed2bbe2064c2895152f9a3e7cd6490e29e4356bcad38f21248d542e49f865d36464baad86d987263e24d4bbd9587290a24fc32e88e510025b3449e9a0f007a6c34be8950b2a925b44bf589391f4a4b64c459569290e38341da84ed2a864f2a98fd4852b0e24ec398931f2b0e5c44a42893b3112638a98fd31f1032206c9085889ab5e569cc4458e3ab0e5c44a42865d330e24ec4748935127254148cc8fed103249b2b88c93d12761cc4cc3995d1ead526ea558deeb30f661cbe89586ad3f13c4b4f5987a90a24dc2e8893f2b0e24e4cc381d709a2526cb8898e32e2224e4cc39587290a24fc99d9a8f09a224d41cd9188b1c74124cad889f1d3e638c3039076a31324dc2e88801113e65f4c71918920255c4649f8937330e24e4ac3948526765c4449a9a8f09a2075c13080a90d76174432e9267058a115caa399d7244e648c7da8f9d008a47248bf9ae70c660224a3e92413101526ea428937126a174449e837d293601fc01f914ca67724dcb88893aa7ff1974c2486ab27fd5c469039586b30f661ca42d485126e5c44ac3933b2d3623944069059323a56b433089392bd66094afb90e72ace3e9cc4b93452dad6096a828934a90b561c99d969b11ca22ec40685d5113e521433094bcae23561c49d9207126e239499d880d20b26474ad697bb126a073449c971130494cee99d96552b0e68cc96e9663126a4b7cada977b06fa24f44af80a928ae24fc82c880120225f4444f893903ae134413098a11fba13b4249848f0bda055c913956b0e761ce439b96652fd25cc449e9a951f6e5ff2b98d731127e24e4268893d1e4e3ea4a678efb23e642cab98d2652bd66a3c7829731216555ae1c180a9127e3decc1b9a8f351657e477f9923054a3fdc8e880892a8655aa99dd58726761ce439b966520b24b7c0e5873b34664b74b3189352b6a5dec1be893d11d202a4a2b893f10025f44bf496cd12720984c508fdd0926123c2f68157244e65f4aff893f25be24d4d19837d127a56d4ac392dd2cc641640e588012fa202a449c82611fba1ce439b966511d25b34c50848f244e66b449c87270e7605f40bc993b23926a3c77f55ffabfe4994b028fa9231957feaf59a8f1e0a3e7477d904723e738b4ae2533bab0e515c40090e6a0af24fc1cd84d12ade257c7bd9a8f35163bfc8099177243d56d6d19837d127a24dcada85d52b0e23a496e8383126a02a496f9457127e416440097d1113e4404d0090570b3a580c49c87371182599499d97e923e61554b2895ff227a13b424795432e7d47ce49b893d23e63b743cd917b1fb168ced1987271d3600f4af296550e76561c39c87372cca456c43e905925be072c49a80a9127e2394be896cd127262842479227273168ce74d803d126a02a496f9457127e4164ac397d11272075c268826131423f7427684e9091e613c8ed94ab0bda489caa18eff306e0a94d194e9babca227c49b5177b51e098449f839b015245dc185808935163a6c7fb55e5abca24e4ac393930e721cdcb3299a320c1579649a80a920b20984af28fdd0bda561cc50848f007a24fc26892df2726072c398873b28ae2004be8997d244e558ec2794ab3245579649b85d5126a416449f84d12b0e4e4c96f81cb0e621c9c39d906111d2515c40097d132fa6a3caf29563268a49e4b1e55e5927e13441cd956f2bca404a9c9d58728ae20048735061ab0e4184be88938a0c34b7cac3945720b224d413080a9127e24f4aa48e291ca224dc2ea9a3120c213440eb880120225f44880997d0e7649e4b1e50b3acca24dc01e88e5127e62fc7ce9149268a42cc9d485552726594442094fb2e7d) (q (ReplayFast.packedGroup 6 0x494c499530990064c22929ce61126a53f4929893b260a24ec73089351dda53f4d2f893d24a666ccb4896f7127653f4d2f893d24a61f943d090790dfa56fab7bda711e014c1649c92c91e1256fa9b4c5d11e024fa429a93691ea956fe39888c324da20149845253b4be326449e94fd2b0e2dec73089351dda2d0479a81cb015213c462f893b19ae2eec92982491fca669459681711e6e44cc133825712722e3c7c690c127de6964c8395bf26c660fc982893b240e53f2982d7c7260a24ec27880a903963bb4cd289391fca44cc1248f3727de24f43ea86f112761c743f296f70f423f0c29a8ff4adef24f4b7b90db33d669c49a9530598965bfc98298b5195e66ccabc916131e6612c9c395d51e525e3c694990b1cfe4ecc9a996e72b6e4f6ca4c8d172ff25c84b968cb72d966b6ac85c93b34e23c02982d18b12755e3ece7978eb4bf398449a9587039602a427884b900fe40dcd2f824902de05c4a3e8fa121820df47e0828f260a642c1b58e3d2195697eac394fd0ba2651cd2f893b0fca54ac35487310f8954ae7bb889f2351697e03f893501520df48ee54fdab0e072c49a80a91cc224dca7e84b900fe53e4d2f893729fa657449d871d1ead697e01e843b06fa3f048ad9a5f2c2553f673089351dda24dca8289392f6e057449d893d29fa66347bb8fc12a56398449a893702ba66347e0843b007a5f1c49e84f1039602a4d5682672a0a24e4d2a83ab08621134ca589052f425982ca5d8b5329659bc8ed552b927e4c1c463952b35863d6a730c93b0e62398496e99b78fca1f3a730c9332b0e2dec730893b155e4a3c95999b7189645847d7941b36962eec49a8ac1281e542cc278f31320e56fcd7d9991206e326465798f324ee5914bfa52779932317c5bd8aaf251e4acc5608933126a503c7989907307e5bfc49d873119ae2d04b2290e7292624dc59792a10fee200493b97791a524a6ad7dcc5f12763984cdb8c4b1f5e2eec499958716f62abc94792b3158224d4a078f31320e60fcb7f95bf307a4584a0d873136965ba4d7d893b1f5e24cc49a9b4b03963fec0b59860b5f72d04d18964521ce524c2f68937165e4a84baa87f71002601ca2093db1a2e34a464c9af135f63dd2a0dd41b25ba24ec39887e50f9d506e499958712761cc4da5889f126e5d247ee913332be5954a0d8d17294a53cc9178b7b165e3e34959889d189627a45dd8c5f19ae631c64c8ff300f22abc8ed9707320e56fcc1f96ff1bd6078cb74983d174a612c9b9965b2f3e6184ab285eb1d7624d45608ea51f72601c9ed8939205a5fe47a5989d9a524462ba4c5ed30c13fce499995f36964772c63c93336965102730c93d1276591449b9a25288151ce8f393d51c0a51caa03c667280d3ebe7b2893aa2ab6adcc25937d1c9d48dea52823d21d94f06904832b278144568c891dca3ef3e74a364dff9c4e07dc6ff91f7222a48dabebd5872fae55a2d7ecb7b1f1241fcd7e58e1807a4bfcab4530fa61e63848aa90f2ae4b5c947d7843d22514f1e10d93c71271479698793e91e0216ac8f25a4b8ba2227cd25549fa7b65fe488c5221af5a4b22d35c9390b5269ac9105967b5d66332adbd5fb121e2414951893eae3f2004b8f91009f7f24e42689676a48b561c25b88232de653aa8c3c941120a461ac23ce3b009624d28bbc9410cde467acd6c7f9117657ac8114fedb572393ad51c93920fe2e445bd9aa925663f7cd51556f8cde680ac5cc16f1b8a372427898b8b31b24dc21d998ca95b52b4ac38932a95b2004a56807f126552b648286673286467ac46d587126553a670d94e89c2f24cc49f8e1d07fa046403981f1264e385ad33d655113a227ccaf9a66a213312c8b2900b254953ae9d194eb1df56326c64832f22116d3e7c08b4123066d3a790c9372ad25d52ad3d5d5196e3ca4ac99b3aab5f02a4d2f5931a566641cd149931347d66167949b3ab5473e04d515b3bb0be4ae495e9b3b206949966eb8dd31a2e60f4c89578da7665e32cbbd46f27aa4e8cb448efe9f6f6b848ee50b3a1860322a74ce2103d14e5e78680f936414ebe0e39752b02322a43b398109d3f4bfc7e058cd96f63e14c6694649ea72decd5492b32102641c5a08937165a460cc318f52a5f35954caf92f89dbf2abc7335791ae0e4d8cac38b7aad9b24dc21d803d2381542e03c80eb23fd41b649b803d08766634a52906d245d490e49a940f2e1e2b04ac39aa6b5fb2cbc7dc53dfa2661b2cd5e5a63896e698ad33c93705e63e7408a94a534ce07cab11c7372c4657aa712d1c12752456270fce1f1c495f4682389349c2f385c9e55b0d815a3fdacb5c18132d56676b96999ca63f4adc88c5745b5ae5d14c2555dda2ca4aa2a6ac4eb08b65352d5ccb41357145f62c1917ca98b16042c1951521be1b9ca62599db33a4f24aee598784da69ea925d99d2bbb57749254ee19a2e42a47704dfb9c1e3e829b4da3926d16bee5c789392ff26becb5a9b151bf56bde3f287cea40763cc9015119a65650f4ad095d5256a5cb491a98d724973cb481a5a1fb43e5fbc3e8924aa983095ca6052b7a37656168b297f8b61f45a4a8c58eb887e63aad74cc99307e4a74d7498f3361e4e1caea8f292ff65c84ac298572daa4adad9dcf8b31ae6cec88c5757aeae2502a15c80928556ac6ac997fb3561561ea42958735ee661c98f89352ef6) (ReplayFast.packedGroup 6 0x648a888d5691df65e0449a4f199e32695487387f7127e20144019183126e00f4da596532b0e2dec79a95b73322664ca179907307e2eecd0785e92a2a60dc3e387c52bf21f6493094ab28953c66da5893b34aa439c3fb8d29127e2004abb916518c2335c9df939f2b6e429c62591092dfe3c64aa48c9930964aacad092b5246a40d479698d72e5a575465793869e336d2c49d9183126e55a477d97811269526e49d999133262d4c5dd9a0f3596526c3ec8f7b0f8e603ca255a99a30624dc01e9b4b12766954b29958716f63cd4adb8b2f1f1a471c5aa8b530c7a68d432199910bda055c4438ff71176230449f92832f0e641cc1f8bbb341e090c11e9a9929363c641bc83831ef643c4d6891249f13460c4f499f517762abc7c4911135f9403666b8d17369624ec8b28c6134aa227488493bf273e56dc8538c9930964aacad0889b13d2460c49b844b2aee00f4a1e95d52a4e403464c9b4b12764594c258c6134aa227488489e91a2e55dc66b9587277e4e7cadb90a7230624dccc88b5516a6493c2f6815702e655a44438ff72bf222ec303860b127e34a415391192fa23e74b9c954ea49f6d2c49d916518c2695444e91092b6e3264c259183126e112c01e94f322524bb47fb924f268a1bbc8a483232fdd493e66b93bf273e429c64c889b13d2345cabb8b5516a618f43219991249e34a488c88e31e7e5dcc78088731dc65f3c76497371f8e589477c88dca01b403464c9b4b18c224ecd2a889d2212226c4f4957719ae072cac393bf273e56dc8539183126e2d4c2f6815702b605ccab488871fee22ec460893f1a524bec153911911c638d48fa9937268a52a4d0f807933b25dd470381f2a01b44a4976900d2ace1ba4927500d99ae429ca1e95d51a2e34a4b9698d7251240d47b68d3d2792564c6578cb6a49f4efc9cf8b5516a618f43219991117660dc302924f11d63f2c3e791a11f8d493e79f924eb6976954b29958716f63cd4b7b93bf273e56dc8539183126e2cbccc88b5516a61cc4da59abb320e00f48068c4b201666347828aaf288224d456097d5193259c4a54915927663e14a4695772e923d947309755300e2eecbbd8f9d1a2e2e3c7c49795356e5c84c7d8e9f21ce112c9768efb1fee6b6acc6d5b7230624dcd2a8731331a3c2473b900d007a6d2cba48f652b46437c7a1844b28364cc43a797ef0f9e1f648ad82c735c56b6e14591489d3f1fdc4008d291ee940368d195b6b31b230c79e9836b4ab695449d8731230624dc0ae95b734aa24ec8d1998d007a10eccc88b53369640343ec8e9f2935646e49b8073007a1cc47ab99b70fb2646ad2ad5b734aa6b6c0e681cb1282238c8cd5adbb4aa56dc8c18937277e66445a99adb09e26a74899901d126a5414bdb8939364624fc2da9541230624dca828939127e16d4bdb95872b6e4e7c9df99930faa1bc496d908f127224fc2da86b132ba16042c18ead2e9a4c5476c508f8f8e423c8858ead2e064a9cc108f011ffa50b407598772455550621d803d058a1fdc45d95411e1a3adcd5593dd1bdd4076d6d918309e2695449b815d2b6e2d545a9863d0c864e7c9df901d127e24d447588ef2a0a59fc49c5adbab6e570cd2ad183126e0574ac395b7277e6644cc9843b007a66341629755225269548c1893702ba5d5401e95872b6e6644cc99adb2a56460c49b843b02ba6634162953b2bf656dc8e38b5516a618f4d1a86431bae0c8c8ac972521b6238c4a081cb09e26a7491483b9296269148a494e31c8a38e47ff8f1d1cda116ccbf9b1923493ffe1c183792bf659bc7ff9667121e24e2b92c3230fb224dc21d82c52e4a1bc49d45725a2924d149d45adbafde6b6c4a081cb0fee5c9486d9635121e24e2d2ac93f3646115c4a0880111c62414875893934aa5f04978934321f642d49a297ef2c6a01e44208361282e3b8c7649421015a430caf1994aaf8356dc1629183126e0574baa88e30876200401e91292b0e6644cc997c134aa460c49b95b711c60b1401e843b16aa2d4c6eb8323325a6b1c8ac57c1afde58d4be08361098a12fcc379af8b29738b4cba5a55ab6e0b148c1893702ba5d54471843b100200f4894939f277e1f641be97c11e025fbc1919ac6af831bbcbe08840b58f3a74d63552ba30624dc21d815d331a0b14baa953b007a44a4adb8b5516a654ac6eb90fb22b269548c1893702ba6634162952b087600f419182fb051643ec0e584f1348a52c2d2ac9410ff2238c9788e9caa57460c49b815d2eaa00f4ac395b729525fbc03c9adb12821fdcb9281cb21b6563c8f05adb8ff2238cb92553ba30624dc01e95b7273e4efc1be992d29523c349e0837d00fe561c17d953b06c2430c0648e072b6254faadbc9332b6e24f2abcc1cb2af22502adbd183126e01fcb1f8934a167563c85954bfb3be0a5419194beb5f3460c49b8b5516a668d48789a3709de6be26fec933127e03e46fe9a371f5955e60e681bf2af25f82c85ce4326e15b16a399370b4f3335c7c2948d31e6568495a9235206a3cb4c6b972d2baa4e1cc259ab72dfe69e46308bbb2d8a49b2875c941039a06fc8759579920a24e291dc941233a3eac91d82a5127d4d4e4a097e12332238480b4f5db28e0eec7ae4ff5926601fc8a494a3051e65dab7bd3d3230624dad2fcf370ba209229a3d8612f764d1a982c24936465e7cadf8936a4a7)))) (q (q (ReplayFast.packedGroup 6 0x429c597965333222d545a9940d0f8e24d456098550d625634d4f9aa330c2221c5dd98072dd252a48ac8f2b26c624ec63095f91176055c0b9993b2dce5bfc6948ff727b65eb4d789741349232649d497f9107250f468b9150b6976d2c49d81cb34aa561c8c1893733262d4cb7b811b276e12dcd318f21088e585c03c829105865e0c8a493fd127d5bde5aa8b53230624dcb7b9b3722b24eccccb958716f6594c79a8b2f1f1a56dcd2a92832f0e641c9df939f1f8601cc0568f051a2e55dc01e9b4b18c224ec66b81cb0c7a68d43218aaf1f4a4bfc3ec837907064f747598eab23f2436c47188ef11d646540f78fcb02e6627c3e78c4b22121ce439b893515825f54b008f85195e3f6cb338d292d724ddc5dd92a0a3f35bdc7829a552b6e460c49b803d015a3e9497f87d9277e4e7c7e1907b0dd23cf49a2962f3696318449d974d2212312c5aa8b53366e45649ee8eab1d660e0c1bc8c9932022abc9d999911f3a52a4ac38b7b2ca63cd45978f8d25065e1cc8380731a2e55dc8b28cd70396429c8e39a35126a5f547c28caf2dfe63ccc2595a1270e5754a9391f90e76684c7bd88bb0c0e182c49f8d29054a6b44b9691b131ae033494498df206a3cb481084810926661cb3381eea3f3460c5aa8b53126e47e48ac5b37ab6e4efc9cf8fc3015a460c49b803d1bae5fbc3778fa5366e3b22b7bd183126e6d2c49d96f70e76695439395970bca3c1cadb8edd1e1a52a48fc828b2ad23becbc089349dbb3b74a7f9183126e561c0e59b4b12765bdc39d87271e3256dc9cf93bf30423c04d9b86ef284256dc3778dd70396561c8c189370fae5dd4ac780f92ee612cc256887321e23c74d0f54219f8641ea8fcd99112763c347ce9183126e664cb179149089663fc49f992312693b768c189372b0e072cda5893b2dee1cec3938f192b6e4e7c9df8edd230624dcac381cb369624ecb7b873b0e4e3c64acb88050bca00f4adb8b5516a618f4321939f277e3c34a5491f911d63f0c85c93dd1f8e456c4609a0ca3f36d2c49d9183126e561c0e596f70e761c9c78c939f277e3f14cc89b4b12763c347ce94a9230624dcb7b873b0e4e565c40285e5007a56dc3ec915b2fa6597cbc589349dbb608478080790dde6cdc76e91f92eea3b8cbb95b378396561c86d9689015224d2acbdb4b12765bdc393873b1a2e460c49b81cb2b0e4efc9cf95b716aa2d4c31e86432bd6565cadb95eb0e4e1cec8c18937007a6d2c49d999133266cdca1087d92eb201e48c18937007a453449a5421b69624ecaa495b7230624dc9cf93bf1f8642e449a8553015259c4c105b37ab0e460c49b9b3700fe0df4a7c9420b66f6cdc39b8739369624ecadb9183126e2d545a993a5341e24d4bbd967125f63bec8ac9823367224e29d2cc99366e57acda58c6112761c9c8848c4b0e7655dcda5893b22ca3184ac38b7b2ca63cd4557942f320e2eecc1f96ff3096460c49b9569165e4a0c66b9a55277e4e7cadb90a73322664c5aa8b53126a2b04a0780a92ef659c49d292a125f63bec8ac992312724f6c9dc98152ff20f94335989cab2f24fc78c95971bae0c8c8ac855321664aac78888bb0fee1c9c39d803d13b223bc4758fc3214a3f2c9ee8fc722b646843029a0ca5574aac3ec97d3268a3f0cb7950b3abd656dc5aa8b53230624dc6eb91590aa66d2c49d958703961cec3938f19273e4efc8599183126e00f4adb87d9229a24d2859cfc32171565eac39183039656dc49b94a92fde01e437788652ee6565c0548934a5574e7c9df8fc4aee7381cac781f321b65dca78cc03d00fe0df4a1699df2aae381ca545421a8423bead9bd5b72bd6460c49b939f277e1f04a598ea128823f0c85c56f79a2e55dcda5893b22ca5bdc8c18937007a318466b9a552ca6561c5bd8f35366e4efc9cf95b7214e2cbccc98f19230624dc01e9b4b18c224ec0e5958713d2227462592ab34aa27a4b7b96532b0e2dec79a90b3369624ec8c18937089600f44f4889d11366a649768ff7230624dc01e9b4b2ca6561c5bd8f352b6e2cbc7c6949b307e641c9419786a16724fccfa8bbb307e6aecc8352abadfe4aac03f837d29f212e4bae94bf051e42cca5452ab99326d2c630893b34aa2274884889b13d2460c49b844b1a2e55dc8b2803d19ae072cac393bf273e56dc8538b5330964aacad0900d0bda055c0ad81732ad2221c7fb88bb118224fc69492fb256a3f0c65793872baa5cb4c6b9289206a3cb44718e3528ea64dca7f94a92fde687c0f9887311f208ccc05500d913a312cda58c61193224ec8b2900d2ff24f6cb7b95b72b0e6954da5893b1f1224fc8c18937089600f49768ff73322664c49a80a92ce25deca5499231df60a2cb174f19a1ce200c3fb8801100a24fc6948f1929f2055c087948719324bb449c8b8f08925fccd14949f1e6a68a47c68f8526c64a0cbc3549fa53a4a94557942f26c6527ca8a8bbb15825b9cbca9ad72e424c7aa4fcb8f2b0e2decb29942f26c66d2c630893b22ca664c9df89392fe63cd4d149b37253a4a94694957719ae69549cf95b7214e527c8c18937007a56dc5aa8b530c7a68d432188c10f8e24d43ec8fc701525804c3891daa93f60dc2f48bbb2dce6124d6b8c4b293d3c66da5893b1fee3c64da5893b1fee695487387f7127e56dc8c189373322664c3ea9111281a24d4b3894a923e2) (q (ReplayFast.packedGroup 6 0x642cb728ddb1f4138d649e89331c6a0a4c9b851f7a3ee6afc6f389331f5e24f497a849b27ce656c49b51f7b57e24cc7d7893d00fe12dc39d87270e6224ec97a837d0532072c71a834928ce40dc70291f729d55d4ec9397531df56b2e49995f93596597c8ba9590b3b7648cd4ecdcf1ba6438a7d7cde7368220047d78de7357e072cda099e31002238c49984b7353a37241d499db2ec6440444f971f0e76223c49c94911f3a670c45d87d92a3a610c1e39148b53b379c4009abf126a072cda08933245a12dcd4e8e032caa266421f965f079643e44449439232a557ccd189392922084c10c8f9d32560e241c3966f2be5380e6f39abf126a072cda09a9d33c620044718933015212dc70187d912be610cd4a914929760ca4c7e89393346222441c96e09c07379cd5f81cb3682678c49984b71c061ceccd19a95127263f4c3e832928d9380e40089332202222498193a32eb93ebe49d8faf283643e2d4ecde7357e24cc39d8ff72202698c49b5843a68a0f44c215213a5a6453acf9c80d33e5670ed5f893336826a4425b94911f3a670c0e5931d242600e440688bb31fa67bcd4a59c39bce24cc71a923f052224fcce19148b04f24dcbaa976334c6111c0ad8ff730f96d0649985ed0baa5d52909c93f073651b498e8efb0072484ca8e4de79bce24d2c85d90b23cd379e6f38eed1265379e4998de7126e24d40e584f101526d04c139aac9bcf379c49e9abf1266651c0e584b900fe3874ad89a9d127224142788e0334be59b43339573126a227c1be9972acdb24cc7018de7127a6afc49981cb097201fcb36893f2b6213c41248fe502e205bc7d09a81099a547acb9cf7700fe662c7eb914d1f6a061478899729c0702a449a551f927a3e8425c807f1c3a0df4cb7951f1c06485477d8e4323c6432c6ff566d926a24ccd4e89390b6a59b427880a923de553ccd64de79266072cd4e89392cda379c49f89350b6a02a49ef954f335951ce70e9472a6ff0714194832333956a7649981cb126a09842789a9d126e4dfc49e92e3127e66948fd956f2d4561165968b41155e49c29bfc935218a494c49a90c509726afc0e584f126fe49844999845351640dc1dc8e35059a426cb1a537fa5c624fc45d92e3127e2404162937f0f1e3ff40e5893504c21fe4b55939b20663c9ca8d8f0b2e124254244909b244224ca9bfc93509e243149bf918f12654dfe0b8816f28fa43049bf52e389e2379c49e9a83069238d449998451269571e93082c5038a3efc3f29050b57f561c4994de79bce6afc398893ab57f24d427884571bce1cec0e59abf0e62668cceb904712725eac7df82a73246571c4998fb5308a00e4c805abf9bce6afc6f381cb33463efad5fcf9d33465eaab04c73b292a1d34823591b8aa66662cd1d60b334561f625b958727466a44a48987ca9df53bc49a4de79bce24ec4999253240e646a6f3c4f1364624dc44f8933039624d40549a5f058a115c6f39407126a24ccb049abe9bcf24e47df97ab334a379c97286a911f223fcb7c92e335ee545481d991e9bcf3d5cc748de6b23f16548d556f9858a115cceb99232df2438ad5fc4f101523f9413381cb2c0e115cbe39587075659c4d5f947d00e644ec0769543019e4924240848b1c3a647ad5fc26704ae6c8c49b82c508ae5f1c0e58e35054e6afca279207208d4b9635885810b064b92b04db23126e227c3fb96089bcf379ca255213ab0e6a447675827839608fcc13893d126a484c499837d29fa24d413082651272199c48291330396484c4999587304e24f4a169a6b06fa65bc03f9037127612e411f85d128de3f5ccbb80cf1e220a5483591eb26e266ac8608e3d091655cc9b454fd926e53f401e8f1ea6d34da449f5213926a098449c8667120a099c12b9827127a12e411f913303960b14a5689332b0e5f1c1be807f328e50b4c5e996f1eee69ac909893732ee3fd478888a92ae658aa909c37d007a3c7cc905827926a0984a0389389feb24f4cbb8ff5052a10ccc135abdb57a093c0b790c2b2df38d4cb754e58dd253943c49212a1fb24f43ce90fca61740c44a055b98b0256e2b42c1c12d0953b607694ecb22b1654c8a52e591c64b92a77c0ed29dd658608a996126165922ce5d0ad339658d2bd4c83b10465ea29cfc1cd0cce59dad25c7f734955abe21c96aeabb701ccaed92daa09f604c86c56a59f865a947805187928220048c3540791c62414a0353a3879a0f4414893a3209e3bea9dfc9351582503c79854298e6222e4a14565382d205ac0a89101126d4be644f92f8b5db6cecd768d289d6b436c25c93171d6a5d32d2acff729f9699649e8fa134c96d2e4999b4b12826954b29958716f63cd49df939f2b6e429c8c18937165e3e345aa8b530c7a190ccc8999311c6200487595770e76335c80892910e621ce439b95c3189624e45c88fdf12763184c7b803d20fe45948848bbb307e5bfc7e1953f250665a447f8d292f0e3f1c9b196e727b66bc4ba0943d06fa52fcb1b971706c205fc178543da2ca250447193bf273e429c8c18937193241ecbfc93450dde50f4bf795d506463ca48a4844724c955ded2a9b4b12822004873889b2b6e2d545a9863d0c86570cabb87d1202d55deadb9b4b34aa4a4449c907f1282570cafd8b9125d6335ccc48c4b2016460c49b880121ce112c87588e32aee561c5bd93bf273e) (ReplayFast.packedGroup 6 0x46f68de85e9364d46f66f390492caa24cc977893d1f5e2004471989b228e24dc01e9b27357e24e40e292e5237a60dc49d873b0e721cdcd07915b05e640c41948325064e4dfc7e490ad096612b4d1b90af23663ff479396ef2ca2621c88a5049b64e379c4009049364e17a47d792ef127a451c4718de7100220fc9a2962f21e650ac499989b126e00f4d939abf1272071497290f92c06222449d90312c761cecd078fc910965f4c93c82f1295e0c8c9bf8449215a11f425698cf1bfa5a1a824c5e9111d451ed938939038a4b946f392ef127a3ebc40088e3313624cc44f98d5228e656c2ef9049285643cc9a2893b0e761ce4cbe90312c7649e47e4884b127e58f449a58cf927e5afc9e598cf23a16c9e49c9b2709a207149728de725de3ebcb2b8933015224d2b2bd6571cc2379c4998801007a4b94c41873b348e0b0c16390e7113e6384d715883b57e4bbc49e8faf1002238cc4d9883126600f4972945d126600f4be994af05e20c949bf84492671595e49e880111c6626c4998937113e63542ea964521ce4d14cbe893b0e7649e4b1e8934a8bb0bcc8ebd34523ad620e4998325064e4dfc23d84b33105394649980a912696c9ed5f8de725de24f47d7880111c6626c64c893f1a4e6c9c49f89391bce394449f8de712666afc49c92e525de24f47d7880111c6626c0569253294224dcbfa803d02a2517423d848f2cae4dfc99090c334aa5d6417b930d3421394672894a1126d6c9e5a094a1165e6c9c47188010e625e4cab38f571d5252f2d93cc4b17762dec79a8fdf307e24e483f8b9136963e34d1f93632dce6adcce989332016523466b8d17127631848b293db31825fe4ad09b492baa5cb4d9392832df94b9697289349ca3097c84e533988f6620e2569a371fc95bf649d916518c2312c49c907f2dce4f6cbfc8b7b30ba616c8b096fca5cb379c49992e5357e3ebc40092ef127a238cc41957b1272601c2f6959f091e121c83f8b910e6224ec39d8bbb0396626c66b8c991a2e2dec5609a8f22c24ce440092ef127a238cc41957b12726afc49992e52b3e124cbd6847b09da601c13080a90e6224ec39d81cb07060de43ec937f1ca2571449f990931061cc449d92ef127a3ebc40088e33136227c49b977b2caa1cec9729abf039624cc4af87d91d8a582ca084ec59272567cc039a8f08f6121c249815726fe5eb476291491df6219cbe7828b1f863c2c7095339926e227cbee94a121e665f499c893f244e648c8e48caf032a6aa4959893312763184884916518964204c83983f2dfe612c9b196e727b66304bfc95a136925754d5c972130b65cb496795931fcd571649d95c5054e4d14823944908a260a2abdc9052c162372c41d2ef127a1f643e389353106379c49992ef127a503447199f330aa24e4a088ebb0e0255eac41dabf16f64bbc49e87d91bce3ebc40088e3313624cc5609aa9256624d47bd87cf281a1f1c9728bbb3696335c625900b1932345c49f8d293106241446e9595113e506c49b8b2f28263e045a0990730c660fcbf3948d33a66adcb31916518c24f6cc6097f92b426d24aea972d22c259c4bbc985b259e564c9e4914f1a7a34ecaac87a12f9d5656400942b1d762222c41c9350396379c400893312725eac7df82612b3e601c24997ad24a61f9487385ed3516595444f98371dfe24dcafc993b05863942cd8c933336245babf6ccaf22c25fb2d60cde7100224cc130959f09265eb47289ac0a5cb072c6f392ef127a3ebc40088e31266257c3ec940712724b94977893d280e24e449981cb11c60e0c4af83790fb21cec39887390e6e24ec8189a0f1f92620c35985812b2a603cc4389352ca224fc78382611e4e16947df91392b1a46cc887821901a245a48ef992329fe645ac41d2ef127a3ebca03893911c61ce439b90311f921cc4b1d873b126620044af87d90f962404c4152e5b2b61f1c3e789370b025654358858325ca598c49a893f1f9224ec13098832ef653949c782c32a2a3ea4af85883a4c224e449d9a8b351e24d40e5893d127e58f47df85e90f0a54047ce97cf1d8b626c42090f3268a3b12ac6d2ef127a501c49c88e30e721cdc8188fc922721cc449d873b0396563413094df221e085410c808931063e749a3992aa5df24cc9779abf12663ddcca352ef86fa4bbc6f38faf11c6631c49b98d512662004c4d9345113e43ccd5f807f0972072cad899432cf61cec398893b24f2668c49c9a5133ee58dcb5f82f700666714499893f2a920a94b1c8fa121863bec2ea9a6132fa07ec8e6567b8baa4402cb8c07f0972650c0549970a5df6afc49984b925de01fc49a967b3216479c0e5994301523814865567b86fa24ca9a3d169127d54e67fb95692a714bbed5f893300fe12e424d8e1d25de24d27ddd52d1f754bbe1a492531bce24cc24d849300fe02a41be92ef1bae374c4008933268e40441be967b297e657cc7f90e732fa24fc39d99229f5f6afc6f38933096e3ebc49e807f23ee072c81b93af27ce24dccb78727114638d4a59893525ea3e84b728de11bb63cdc8ee91df111640f47bd94bb2bf2611c49d52f59f5e4bd449956c5927a01fcb62596f9266072c49e807f25ea0df414c996f09263e84a3390c32c3600cc6f08e09019138d67d7893d357e24cc03f91f7275e40dc0e584b70e4e541c71a90c323ba4f548ff958f1dfe))) (q (ReplayFast.packedGroup 6 0x4bbc49e88e32af624e4a2193a70e764eac49f84d12fba57e4a4383b3054e38647ce90471269521ea4393a71266451cba8873112761654af58f051df63ebcbc089349f5f6afc6f38faf10024bbc49e88e32ea255ec5bd8933228e3ddc398893b12724e9c2ca95eb1e0a4eacd1d8b411e6a3f7c6948cd73696072ca21907f2a42318488491651722312c64c8d1702b62cb47c69a3f26c63e14b7f984b229e24f44718d3b2ab220c42a99998a29f32bcd58916127924e1c69e95d52e5a4174958914eb5633e34d1f936319ae32bc8b092833561521ed5f8de71f5e2004977893d11c65d44abd8b7b1266451c7bb8731127624e49d385952bd63c149d59a3b16823cd47ef8d29127e335cda581cb288641fca908c61221245945c88c4b0b36326468b8dcd290e55a46578b2d22c23e3494198f3347e43bcd7597fb2b42393c9ed8e812ff2575465b972d2b264f248a78d3d1a765564418991ab47724fcae79a3aa757379ca5093a6aea3379c40093a7113e439aa90cde710024e9c8a38f77357e24cc39395212ea24eacc268f372da624d29d3cde7228e3ddc40093a72bf2497439d8de71002451c7bb8933274e4bbc49e88e31d7223744828939126a53cc6f38801228e3ddc49b9abf12664e9cafc925d0e6224d449d92ef127a58bc9a288e31d722374730890512720714a21803d0bda60cc8e08e59297a11847df8def0fb20de41c19798a97b4bbc49e88e31d7252f449f54f3a9e6601c2f4997ca4bb24cc44888870bda53ca9d3d2ef127a24cc9d3873111c6200475c88dd1cc26afc4829147126e57ec39d925d268a41ec49f893512763ddc49c81c5288664947df9a9d24f25f7c8e48389070e0e0c2219add2d2541ee977893d11c63ae4a5e525da5de24f44718eb9297a4e9c398873b25de24f47d788e310023ae446e8933357e451c7bb890512720714a2195fb127e49749a8907b274e6afc49992ef127a3ebc47188011d722374398893b24ba4d4442393a925ba451c7bb890512720714a2195fb08fa633c7858ee31f865bca771c933126e00f48a68934a0f707acb79907b324a24d283dcf0b1f854ea64999abf228e3ddc4828939038a510cafd92ef127a238c9d4944920f607ac771847d1e023c2cc67525d927e4e9c398893b0e764bbc49e88e310023ae446e8e6112666afc49b91471eee241449c81c5288657ec01e965529e621fc43d91c124ba1f649d4944922b243347ce998f126e00f48e08de51bd6420c93087cb296644eacc7da0522923bfc84b998f31a1497649f8933357e451c7bb81c5288637bc92e8e23025244ac23e91cea74f4bbc49e8de71f5e238c4008eb911ba39844999abf126e451c7bb890512720714a2195fb007a345c9d385ed1112595497c882d106e47045a08d3b30c267cc49d893f1a5245949448de70bda451c7bb893310022224cf9893f30c224ec41b9655357e241449c81c528864bbc49e88e31bb20a947b68933007a6afc8a38f7725de24f447183b508fa07ac8ca94491fee54a27b6d9751c8a5d743ec907b0f0a1f3a944cc9918c2312c49c907f16f62cbc7c692b31fbe2e44a549a3f26c63e14b7f984b126624ec884893d19ae4a0cbfd8e4f27b66304bfc95a136924ad4aea972d31ae4a2481a8f6d1a7a4f24b7e8bbb341e48dcb9996e0a74f379c4998801228e3ddca7990e69cc3379c8084eb9b57e451c7d792ef127a3ae473087d5274e42f474e8f671d46168c9608f62ab9b13a4ae64e619bce4bbc49e91611cc24594d5f8b7b280e2e445978ac11f024d8c6258de71266402cd51948d126a503c66b9b4b127241fc49b92ef193224f47d78d17155e54cc7c98e4f356e4cacad09ac10e621ce439b8c6120624f6c5dd94132ff25bf45a09b49250a575476892d52b96484ad60c9391bce24cc8a38f77358266c4c0394f31eb16b066f38933015224e40e68937007a451c7bb92ef127a238c400893f09a2439cc2a965529e620dcc1b986123825b84afc8deb2c7a0b0cd6098e10d625af2cd8c5ed33e5501e6f389331896402cd5f8b7b165e3e3495991471eee3ebc977893d11c632644008d17280e55ec5dd9b4b19ae66c45a090e7347e506ca79882d320e45942f697491a7660fccf98c61291a34a4b7f928330965f9c9ed98c12ff25684da492b52baa5cb4c6b9289206a3db469e93c92ef2616c96791612b2566c66f392ef127a501c40088e32af60734cd88934a5cb01cc05691dca28f379c977893d228e501c40088e32af64b9449990e72caa227ccaf941b1f2e626cd8692ff34a9626e6f392ef127a3ebc8a3880111c655ec873893332be227cb2a890511ba19ac972989b3336456c7849564a2b7379c977893d1f5e451c40088e32af6439c499995f113e595448288dd0cd64b94c4d999b1e12559c49f8de725de24f47d7880111c6626c8a394072af6439ca0d965525ca24cccaf82f30652456cbae93451082227c49b890511ba19ac79e98372bf224d405495af2dbe558cb5f98e1022a38b48e08e152399666e4998f97126e430cc7094ab33366b8a909cd292425451e97292ef127a3ebc40088e3313624cc8a38937007a4124b2a9a0f25fe494c7cb9a5522b60bcc19490491bce46f443d9b2710023f2449c9abf038a451c49b8933339611d4d9390492caa00f497292371ca252ac77f4fc9b3ea24fa7cbcf97126d) (q (ReplayFast.packedGroup 6 0x65049ed932b155e5fe4d0c8e5730b65754cd48f292029451e83989370bbe4e9c88095d7228d658e49a8ac1281e49c2b71db1112765b8c0278934adc75b8ccb18938adc706fc12f96e3126641cc49b95870bbe6c4449d99fd04be24ccac39b11127638ec9309acd230a1f14a6687cb21c24b7449f84630262572473c983922d653fcce3965d32ad572649d846329ea5724afd90b1299e4cb271dd073126e5b8cd888e3ab3fb4e9ccf19101113e409ccac99fd1c761cec39c873732fa24fc9309a1731ee4c2c7af87cb21b65db47fe95991c3a07ac7ce9a051d1649e4a4a93450f2a543c7738eeb1ee24d4ac1cc93b042e0854996cf9d265a6812a40c93b054a0c8c8d84e3b8bbe4e9c880889f33fa1cec39c873732fa24fc71d930b1be25204c1c56e392666c4449d9073126e63e4b7191d3039a4bbca439001299a57ac7929507126a099449c92612a26457449a893d00fe24ec22e82c52e1a4b9ca6e8e3b06523e74a4090b124b23beca29828f1c66660a8e9d6e320e624dcac39b11127663e449e807f08ba591c870893f23a641cc49b8727230a1f1c3ed93a70e4e177c8cf91991dde3dc4c6d51d386fa6564c1c89392bf6097c09881bf23a63874a408039216a105cb7a56e3b62224eccac9a8f1271474e49e893f052a0a948e95073a0e6683ca205073a0e65b8c49e9073332a24cc01e9b11127659a40e692ef290e4004af596bd341e4b94a558933274e570ccad90e72bf6595491b8f971e4559a6975893cadc75b8c49f5995a0e617a4cf15073a0e666544999b11351e24eaccad187127141ce839893d332a41cc49e89332cd26c4449d82c5127e4af497581cd25de521ca6695eb24c25af449a90fb325257ecae15aaf807a10ec85a9aaf1dfd4af6a909001307141cec558934aa4b24dc0879524b6231cc47ab5a6592761cc47ab512186fa01fc01e94f9022a677c7dd515596f63e349598fdf22c232bc66b893920fe2e449419ab1347e659cbfd92fd26c65bfc8aa9386a5a7335c49c907f172245846578b7b1f1a4acc7ef983f2dfe612c9c392fd2fda5fe49ed96e72e0e4d8ab6ac1ad2cdd3e2e1be8fd6b4bb00f449e8dcd00fe0df4a7c9a5ca70b07449c280a500ee12e4c859612a55b4ab49258f8b2daa4b4c8905973815265cacb0c07f32c22502a39d47324295f3619197ccb4c302b46e59a609b9b371c6e69a64a5cb4b944995037ab0e40daa42d48512653e2e7c59b1120e548d67c59235257969e68b08de734f15be6b7c893aa087410c6f391d8b37f66fc6f395e0ad8b5b1449956a5ad4a24f2a9cc03d2a716b2e22b9acaa98f531c49958c3a26a630aa14c7f7285141d62e89074a747561c9d154ebab0e53aaaf3cde72bcd6ce6a8a9b38b6176c2c4995b21b64224caa40d5212901441ea909106b53b3744d4e53098e6e4c22a76d4ed126553d6a9094f4afbb5f744a0550baa1624caaeed5dd21fd4d2e6f3934a9bab375c6ea55d189a25742b23c4b92c8e2502b57c4e72d5d67fe1be8932a9ab09b4a6a53afab0e4ebababcde72ead6c1e6f39b06a2cf561c8b35015b676379c80a557baaf667fabe2c1c51bce5f12c2bd58703dd56c6ac395b0a873561ca1c5585ab0a615a95bd2b730ad6a46ac39a90ae73561cb9c50d1ab0e434292bd58724ad651eac39946a4b36234086925929e2436cd27502ba056475c17b563fab0e2dec94792b2a0db41b496e963f127a5aa401e843b23b64bfca9a93331e1256fa999c5d1022a03bc078843b007a5f1c1d5933322ae06448f68e211c4606cc0d88fc11df66b44a01909701a603348db946b26da68e48e755359f6a43ec1648fc1266647b409695351e4e451431985d11ea941b61d592dd126e542cb1f893d2d525f1c01e843b29da476c97f80f101de41b499982c905e64d0c87d8e2d1c5e3bfc08a96cd1c2a388c72d9ad1209a107c1fa563f80fe58fac26d38727b6646eba892fcb2cf2deccb350efb4ae69a2c09c2010406604a8a7d7e7310b6214bf65aa79682524cd535035a56a48d4c6b8f8b9f1640d2ac3d58712653cb6ac389329f173e2c6f38f2ca73f4e7c4a054ada95a2502b29d653128166766f3999ca9eb53d44a05521920a250288ccde722313b866f38ee0a497379c92558939bce624a7bacde71ee96c166f39b04b3cf379ccf35ae99bce6ba29bbcde726ed6ca66f39b28b21b379cc865101a2022502c34cde730d15ab66f396acb2f3379ccbc52fd9bce4bf2d88cde736213de66f38f78afe3379cbf852359bce48d2822cde7208954f66f3953cb657379cd955011a0222502d5adab51281481e9038940a083379c820595bb2b62502b25cde72c955206a408940a3f747ec4a05a879bce6a1a872cde721c9543ea878940b49f693c4a052a39bce4a8acf1d9e31281682e6f39a0aa21b44344a051539bce454a82acde720a96626cc48940b20b379cc8258d5b1aa2502c5acde7316962966f398a4af87379cbe1576daeda2502b60d6c112814d266f39348ac8359044a054cda99a2502a4bcde7292d452e8a58940a09b379c8265029a0522502914cde7245168ee47c89409f5f19ac4a054878cde25029d5c7f912814e9e4008940a88723844a051939bce464a7fccde71ff155ee40b8940a5df19b44a05751aff25fb28a3c7390e6e63da6f3cde712666afc8a38f772ea21cc449d81cb1002) (ReplayFast.packedGroup 6 0x1f1c84b89352a5a17a4bd6946932be4bfabd6d7ad1e0a24fc15282c50e7665d4722975d2b463ce46fb8df30fb2662aaaac2c7127e4becaaa8ff6b29324ec8399abf097201fc1be990b3292433c71f8e4b1c8a39241b58349309217a4bb0893723261cec1628ff723d2667caaa5193a08e24d2867d90b20e624ec1be9abf00fe12e40e2984906460a5486798ed255e0b14be380332946105420b9193292e5f1426798cb1ce2435449a50cfa0e66afc49d837d32166524c2483230bd25d8449b90cf20e61cec16382c3126a38a477d951d2edd433ecef94a300665954867907306fa12e403f8295054a38f449f836b1f425474d2050cfa08e24d2aaac93f09a204bcaaa5761852a0c8c03f84b929f200f4be982ef0e760b1c22197611f42464c1b55949b21624ec1be9949321641cc49d837d357e01fc25c8c612d6a3c446eb907f16f61cec39399df2946312c88490cf007e00cc01e965505ce395449b8b2d195e177c7c6965f25664c948c9836b1f42335c783951d2bd65a9cc1e83c70fee345cca98b4134b2460c941990735d6659cb7f904327b6651c7278f77226e5fec8d686a7172260549f45949abf261248678935306e62acca4551da64a1fdca8e519380fe12e40e2836d06aa464c7fc8e651cc6632ac85d07312760df403f84b932160d1c1a4829523d6391c7258e3d23624984d66918505ee5f4c01989371df658e449a9047219e667a8d8d07306fa6afc03f84b9052a47ac71e8e4b1c8e642c1a48347236241cc49d837d00fe12e414a91eb1c7a392c723990b06920d1c6ef873b0e4e0bdca5190cf0066595477d85e931fe58e26efd5f920e624ec1be807f0972642c1a483471bbe24d4afc9073357e12e449d81c50bd25c14c908457126e692c49f4ddfa19e17a4c1b51b1a362469439d8ddf1df6536cb1c893711765e8a867c4130846528ab82c89d11153d1e39887e50f89521ea4385e91e8e41cc560965b2e0a32bca43893f0fee3d1cd2285e91176596c630910919ae45946939073357e0714bde9a0d35b224f464c8d1722c263ccad09b17126a6a3c77681511dfe409c8675705ae0a24fc45d87f7126e408c39c8b2d333e4c248c18caf348a31848848cd722ca312c8548d2720e66afc83f8b7b127a32648b098f931e62d047a996ff30964e1caea8f29256a6b6468b999d35622e448df86cb36724f3ad8bc93d22c232646579a4518961fdc45d9abf16f62b04d5492b3126a41fc5a09081320e6d2ca82902736562cbcaea9863270e6bacd8b4f47acb624eaa43c5e920e66afcd438d172e0a24f48399abf215a521c7a38e190f8e32bccf18c6119ae24d40e298e922c21f546259109155e61fc04394a91dfe50b464c98f32b42071449a8fbf01123184c569911054e3abac56c93501126afc5bd8ac135524acca078f31320e459483f8b412d3a6bac7c296ff30964e1caea9527315a4b24d919813349624dac3fd48720e613448568935038a0984d47987f04216a1e0e284b720826a1c77892eeae0b42b40e284b900fe615ac56d837246a22ecc5698d69c336a3cc1e4f47b3c63184a438cd720e66afc8569a8f35b23bfc68b983d126a09848399abf038a1344094821101123ff4657942d127a45843939109193263ccad087370e723efcac48f0f22ca312c39d8ac11e8e386415392c91d5e5c1469490352e5a57549c3984b2dfe3d4c08a94272ad26c6a70cc93504c2071426881290422022470c84631dda5fd4ae7999f25f63fba70cc4d1357e07140948f47126a098410880891ffa1cdc39c8fbf2b123c3ca169b4b0e4e4424625873b195e5c1470c8d2916823c3c0e2942d09a22b04a7f81f3219a2abca738b2d1ea60eacb754e19acba2014d29859509a224dc01e942725f63864b2f98be9d5f3abcd598e1b247949ae49a940f158249accb18f8536515baecb19376ae0b24f42da9395121e1a2cb088fc32e0a1efcb7595b2b5b30714d6c59e38e62678aa43c93b0e62678a977d59b1dfd678e3f287c4a0e72abc839893733c64bbca4395eb3496678ccac893f362224ec8808457299a1f9c93092ef290e57ac49a8ee50f8e073449c893320e624dc2ef93a732d26c04b4b9a0f35164904b468ef52ba20b14b1e5241926e227c9d392dd039a24cc2ef924121ba5b0401f95d123b64e7cceb8fb4a4fb312cc2d927d196e4a64aea972d2f3a64e49e459e3b3c64bac83989372b0e591c499807f362224ec88090e1127e115cb718f7132b224e4630930b23062cb47c69a5916f64accc838b412506659ca1d8f8f253a69a42ef8cd719365d14bf095fb34764e9c8cc9443327a1c9cc6d9184b27b312c8b2837d27b65fe449a8e57324e4534aea978533ae00e47948caf215a64f496581e921b2345c1e183c922954b2ecac9073126e561c499807f15826c4449d8c61165a5b8c5a0918326162dec7c692b334b2641c941996712722e44870943b2e8a34a466b8c4b22ca0df49ed97f9280a32dcaea972d2d9624d4a07914d343200e4c2d92cab3c74bac49e530ba0e624dcb718b2d2b0e24cc8c18b41155e658a880d073126e5b8c2ef91010e721cdc9858f712b0e24ccd88893b33c6459444f98ff1a524e9c81388c118c2442462591473402326c5bd8b2d1f1a4accd2c990723062d0466b918731ee24e45c8944320fe4d8c7c296ff309624d4560940f308a))))) (q (q (q (ReplayFast.packedGroup 6 0x5d4c68b5019913e160c2c095a30e6e630abd6c935127a5eec49b8f45127207146f99a25126601fc44f9069127e3efcca391ff27aa662c7bb8fb52f5a1aa480c54739e5a51ca6f9c37d1265521693095029e8b3d14a4281cb344a24f425c893300fe0df4a394f459e8a37cc49e84b9126601fcca397bb126e227c1a38349091a121492994831a2e4ebc1e483cb29d6430c2ea99bf127e24cc81b90052bf2474449a82a51f6a3e2acdfcff72a89520e49e834924a63d1449f97bb165a3e34a428b7b256612e4499807f206e072cda58bbb126e227c1be916529062d04d2c85d52c8a6894c838c6121de60fc49a9aa1189666fc94197e6b5434014afc93d52d1241f4c915483927a0d241a389330396520c8b78934b37f32bc7a28d29127a335c499903719365bfcc25905d27b666fcbfc940527ae32dcd5092fc9e8b5eeca5089369be75eec5968f8d290a2dec9599b4b177624dc6f99a3f320e60fc7a294a11a513d1649e97bb126e3d14a4284b9126601fc0e5942d328e40dc9d783d11d220f24bf88fa124520d1c1a480af1cba586c929824d1bb6389c73594a1127e24d496c91dd1f6a0d44a0a82a536893d16a428b7b165a3e3495998e717763d148d2964534d1469649e8d17234a37ccbdd8937290a24fcd83964518c20d249298caf16f6335cda58bbb165a326c8b28ac11f026c145dd948516f66d2cbdd8b2d1f1a68fcc3197e719364adc49e948516f62eecda597bb165a3e3495998e71e8a24cc81b8c9b2eb252145bd903736962eec6618cc506e64e44557926eaeb36ca469c8d3b2a2e4e44557926eb60b618cbf39ad720ba6c126f9c1cb1682689491851a5af76528449b5905a64a1fdcc825869927e6894c3451cd927e0a9c8e650538d96414a9c2c93d29f23e849c28efaac5b58b481a5905b20a24fa739ce73220d5eee49e89332f7651028e5d95d20e556f62da95bca1e704543fb92f921e621a48e54f479e8e5552bd6cf472aab375c6ec907312765554bd68727064646946f98937007a17a449a8f9f12c64b74be9975905e6453471c8e452f1601ccc4c96392a71652694199669be746946578df32f5a1c9c625900b12760c8c39b87392aaa652449e916119323184b5a8dd720e66afc83f8b7b230665ec6f9999eb2f724fc69482a532f624fc152907309a234a48c1926122c2442465798f30646312cb5a9abf038a12dcd4a97cd052e63ac222839b20820fec59687cb32a6474473493cb23aa4b745a083131c9a0bdc8aa96670402615cd0780b920dd65ee68b983d113e65ec5a09b171e6a0a2c72296392fb657e4c1d8f051df600cc49a8ac11f3e54b4962908125ba641c1798aaf24d605f459657db927624fc1528323208e24d2d8bc7271896402c8399abf16f62d0479a893515823e7c84092dd320e5f4c5578b2d24d565ee49d893f054a0c8c2319047126946966f99073234a134449f999f20e646942688d27127e652449e9161193224ec63097ad0e4e442465798f32d6a24dcbe68d1732f6335cad09b16b2f741cc8d284d1127e5eb4393893b0fee37cc191955532f638e4bed9148a34b37cc49d97ad0e4e0c8caaa8dd71bb24694ca4893d1be624ecbd6872706465554801899b1c7224fc8a498672caa177c3fb997ca00757e46578df312765eb4393832318965554ca4893d22c2326463096b520e66afc83f8b7b200665ec5a08f35270224d4baf8ffd01122b0484099071d7e1b2c5c893631f0a5bfcc259387230645848848caf31e6312cb5a8dd7357e335caea8f29307a52846949155206a2cb4b9697cd1a2d3afe49d87270646400c788997b212e24d402585e9127a1cdc39c90731d7e188430e862f27d23c9c7e18fdb0f7e667c49e893f25f63cec72291492caa42e42a9983a9fb718747888fdb0f261e5433e8f6b0e1a4b0c99f8f68aebf24ecbd683232aaa65ecca48df320064e04ccf893b2f5a0c8caaa997b18c265246f99003270257e449e8c9920e624fc2288461127e17a484b87370e723c446eb81c5307a227c813933f30764c947828ac12ebe0e0c1bc966728d64d043109b3927d15d7e694893f168245843939109195e63cc1918c4b2d6a6afcbaf8e4507f65f4c68b8f532dfe612c9c392b1206a5cb466b95d4a34b4694a258e39127e45243fb97daaebf34a402591830bd20c8c62596b52c724f2c77d8f2705165d7cbe986cb165a45529c0c5e92bf224f439383230e6e1ce48398937007a58bc1458e45126a012c9c08935009641cc2f480891df658e4c4c8f96a7034e043939097126a012c2f495f920e6071496e8379231e17a484b95f9127a1fdccd09a0111366254c008f2707ca5d7c82599192f9d60061309800a31f24fcb1c845108c23bec8c78f0528d6588c9a0538185e65954c4c983b2c724e02c4ac5e93129433e7279b4b2ff5463e01e82190426599cb37844905e537cebd695551be641cc2788727231e106cc9d8934a31f463c49a4df3884210948c78934af5b5554ca4893d2f5a24ec1918df3126e375c6ec87c524c2692c49f8457289537ce76b87c6af5b5eb4afc85e9306d5eb6aaa97ad0bd260dabd6c93b2f5a0a9445d893eaf5b5eb493087c4af5b24ec19191a4aaab24ec39d82c52aaa57e42f49836aaab41cc49d9949127a1cecaaa873b12760b142f488bb306d555649f9ac9359a55546e48dcb2902) (q (ReplayFast.packedGroup 6 0x5754931903530be5fb4bfc924327b53c864999abf21c6558496e970b2eba6d04b789195155e2eec96d8c4b22ca2d04d5d8f210586552493c8c9922ce43bc49b4f21aac22abcd5d8b4121c624cc96e970b2eba2eec96d8c4b22ca3c8487790e71932424c4129a2528de49128b3c4b70236111c8b39782a32b48b40e584b7073602b40399a63232a3fa4b4493d51c3a56c4cc589371eee0f2c1e48e2b1dfe3e748d782a5217618ccbf28f171ca66b44d87570bb57e2abc5dd893325b6312c8719165096e0a4414c83d11932465479099b716826aec877dabf16f64a3c9599907307e667c6949b4b1e8a45846578cd7126659148778c6131e65bfcc25938725fa5fb4bfc93db2d3a5f9acdbd48b356555860e5893325b6438cd5f84b72ac266dc2769b4111125c2cb2a883530866982cdbd0e322ca24cc96d8c4b201666dc63092a52ac2072c7a29b4717766d2c8b08caf357e12dc5bd8cd7208209249188939171e2d04da099792caa439acbcd97905220a5c14c83d130865f5c64c81eb106a24dc59698f329fe5bc47c69283217234a4d1f993132ce5f9cbfd879d27f23de2cbcc933357e072c9188b41073612dc91484cd2eae438c8b28c4b20164a94b1f8bbb36963d148b08caf16f6335c81c9a61333e34a4cbc922d0396698c92b94612f8565e65968f8d250668fcbff99672fce5bfc9ed95dd35e24e1ccbc97ed2ff2326403f954906924ebccdf964ab4c348b449b976334c6495cbe1c03d1fee62f417a55619266072c96d9abf096e1fdc41188252892610c0f583cb336e6afc0e58935368224cc25b9561165a24dc56099e92b6238746949b47245a438c5bd8cd7073640e463097c309da1f3cc1b98bd24c257e48a4968922760b1c7fb80ed1f6a5464a408485019a6982be1ccaf22ca312c499900b1776072cb1f8f81320e60fca4696ff2b763d148b0824d04925f0c9188e2704ce6d3ca2793db22926bc46f09387269665e4ba8cc992ea14b6e7a286f1113a1f54d5f84b71266468cc4f87c7126a4984a5981cb3682222c44495f910464b6c89d907d1c3a59c4076944ab5df1c9c7a298490b02160c3599aeeaf1324cc49a940f15822d04a499abf16f624dc59797d52f125bb4da59270af132dec95d9aa2addb4f6cd5f8937165e3d148b08caf16f6335ca4696ff2dda5774ad090352e5a57549c39af12f125ad4d8a937d171e6cf2a77d70736966afc5bd9af127b654ccbf350e3926624ecd5f925334c6591449b56eda91a674c9ed98912dda58b2d32da6535923f4ad32da652cb6612419480391ba637446e7931d25ba1f1caa68f9f0e72438c49f9a0f2a0653bc49c8ffd121e16d4aae59a1a966476ad8fdb1f127600e416299a124c26932cd0cdd31ba2373c49d90e333425e6c49f5b1f8e621f94d26d9dd29d95e6e45d83292f4624dcbcd85e9349a6c7acd0c0450652374c6e88dcf0e761c9c398908305e6438cb2a8413334224fabc8c0a901da00e48ed564180fe0df40645603926a43e4a818f9f25ba53b287ccf47290d5eeed0797bcb5e74b748a657bdace224d2a04d04706425ecc96e9408a85353743e592dd05ee38bc6fb8efaa0874f6c821563392761cc498389332cb658cc49d8731336e1f64b2d94b3126654fc01e92ff24a558ce49b96332b7250a26fbcdf725fd41b6499965b2f6624d4a59906cb627345ccce98a71a515e260e2978935e23264b5a9b132f7956ee95495bb22c26bca82ecc9b195e4172aadc9391722556aa7ac93917226d2cbfd907f1c9d58b6ad0962c9f6f52147db4e738e6e39cca7a4f4599363d14bdd8937240e24ec808916518c2312c87c90731776561c5968f8d16f64acc9d3889f21ce1cdc2ea96032c8240a47ef983f2dfe612c49c907f23062e4449997912dce4f6cbfc8e5722125e14ccf8d2919ae57547949b3b3352616ca99985cac8324cc7a29641127a01fccff9107007e453449a5107af7624dc2ea889f21ae326c7a29207127640448b28c61189643e48398bbb165a3e34ac38b7b25665c1cc83983f2dfe612c4999109274e223cccf8d2921ce580c8c191af0c5e18445a09283220e6b54c2e93db2b0a616cbc28e57259e42247b78f293676416c65792ccac834e9c7bb91992af25b0287cd7bb126e175449e8f4533fe4e9c44f8b2d1f1a24cc64d90f9127631848089587296644245bd8cd700fe4accb208bbb2af23cb449997bb1e8a24f4cff89372b0e01fcb208bbb165a3e345bd92b30baa4e9c44f90f9127640448b290e719ae31848848c4b0e6e52cc74a94a11a525f7464d90291d5224e45c88fdf2bd641fcc1f85952dfe612ccc59791235e5b9c30893db29325e14bfc97211cae616caea99a933093cb68cc97e12d8254847bb893917223f7c83f983f195e24dc59689332f223cb45bd85d5274e227c87c8c61294234a4bee8bbb2dce662c87b90d7235e41743178611211252648dd51078e6e441a8ddd721270e46ecac295a6ac834e9c49b889f21ce52cc2ea888f0d62621cb2085950c0e662c8d64f459e8a5eec49b97ad2032072c49e97bb126e3d14d5f8df3165a3e3455797072ece2decc838f8f230654cccb3929d12665f545608935281e689425c807f1eca318444f90691a52177c64d8e1d03d651cc8ff93d533164b5ccb9834706923ed4c1e90d72dd24ecc657990b33762e3c7c98e4f3652) (ReplayFast.packedGroup 6 0x4482d23c9331fee691c7cb5a678ad224ccccf893734ce1994b0a8581341e24d48c8948921f1699e2da890f1e8a6afc49981cb343a345c5bd999f165e3e3495988bb19ae24dcda590a90ad24584782930718c224ec5dd9a6711765f64d5f89330396667c49b8f05260e24ec01e9855097201fc1be94f91fee677c49a80a92b5e584ac2ac9351932667c49b89331e8a6afc983893b22ca31848848c4b177616d44879a1d1a2e2dec5978f8d2566335cda590a90ad24584054941330aa2d045c79283347e4d8cbf397ff257650ec9ed97452e825684a865a67b1fe61b4b2a995f189644247cb91651fee24d4a098b41250668fc65797e735d65ffc95d96ff2bba5684a868c9934ce50b2d0ed0e3343a20bcda098fea60f3d1439887f7260e6c0cab24f4185163bfa85bcdd91ba224e485b973b1e81699e499837d00fe5d74d33828f1c0e430cb2058e7a2c24caabc6cb412ef25e34b90570799ae32bc7a29161357e2dec7c692b32e0e641cc73929d1266658cafe98f32b422b04d5b93872baa549ca9e92352fda635cbfc98fb2e5a4f6c7338d2918c265945dd550d9e8a45846578cd7356e4e1caea95272a7a48d4bf698d72ff25cb49ed8d292a1a3182871d0e322ca3d148b08caf357e12dc499839b25b61cec39387311896318480592a530762eec0e597fd245a43a4c8096c312723264c1398f3113e24d4da098ff1a524b4c59684472ef660bcc3e57fd839613b42669228b20324d449990e334f648b4c80983b126602a4b388ecf2c7e6afcda08bbb21c6459496d87271896402c3988c61254a1cec7a29161195e2decbfe803f007a257c019995f165a5c1cc83983f2dfe56eccf4807f00e63264c25938721d26b648d48f4522c232bc871916525b61c9c625873118c260ec5dd89332c7e6afc5bd9907307e5bfcc25938720164a94add9b413696335ca4598ff168234a4941914f25f946a677d82a7208e597c4138823104a5c048d491af305a5bcca248ecd2af96b66d5f9b4112666d2c96d873118c21c9c625873b21c6459425b8b7b19ae3d141cd83d3352a0a449349ad9336e2e3c5a098ff35625e5abfec1cb12664b6c393873b21c66afc25b931d2ffa52ec05d9a95079607aabfeccaf21c6459449992db0e4e312c805873118c24a947a291610e764c741be8c9931e64b74c1d80a9155e58fcd5f9b41281e2eec5bd8cd7227653fcbfe8ac11e62641cc1f96ff30964e1cd5393db2ff25fb497e98ff1a5148b691684b7317a50e4c0c95b0b4f7099c27684cd34f55e5e69492fcb3d3072c25b99e903d64e8cbcb5aa7a81e2eecd5394131f9964065608caf21c6459449992db0e4e312c805873118c24a947a29161357e60ec05480ed0072590464c98f30e760ca498e92dd008a58fcda0940f17762dec66b8aaf3202477c79894ff320e5ff4c1f96ff30964e1caaa9aa731fe4f6c694991aaaab118cd7399b6b0774b6c7a28933341e60ecc4387c1126a5554785803929da0df482091031f8642e4a7f94c2a083438c49992db0e4e1cc4d5f9a0f307624d4aaa804501da0ca401c9887100a3c1c2f489392082609c1219901113e5dfca809ae6aaab6afcc1d8933126a4b6cc4388050bd2438c398873b096e555496d983b310e201449a9a0f0bd21cc439d90e32ce23b3cd65983b20326afc08c92db0e6e1ce4ac4983b0f82621c49985e9096e0e6c49b803d088e607c8e093452f525124a74555592725244d479acb9dfe6b2cc91583bb41e24d4c1d92db0e6e1ce439889331e8a24d4d3295552a9560eeb3892db0e6e1ce43988933357e3d1449a9a652aaa24e4ac487270e76438c25b8eff32466a54afc9655079660ec2b49191039607aaaa5dabf0232376449c9589096e072ca1c81eb2e7653fcaa59053a0a624e2cf6cf9d05ba0b7ccf65555b57e24ccaaa9a86a5b74b6c7a290e3357e12dc499839b03965584d0785e92d1260dcafc9485309e57ecbaa8f0b1ba2374c70b913b298e53fc96e93dd0f9e1f1c3ce87870f061ac43558ec0aeab072c4999abf096e683cb44839b1d9e5d540e589331e8a5584d5f84b721c6683cb448ecf0736613c26684c925b617a4c1b95f9290a24e4916976f113e1fdc401880524da54543e38ee50f8a4b743eb92610fce24d4bab89351e8a20943fb81cb12666afc25b90e3341e5a2476785e90736090c2429781247e600c6ec949d1de5600e77f8297054a600c8ca87a324895d5ebab926105860a9c8e699db217e385485b94c0aeaf5d5c781803321be5624a2d914caeaf0e6cbab90e312664ebc49a8825104e1fdc44f84cd099224e4afc81cb12666afc25b90e3341e5a242f4922d1e8a54646e48113248a0d2ca1c88b30f461e743cf955122f60d3cc5e8f152d2e3c4c34c911735a246acc5d8236aa334e8c8ca8efaaeab24dcbaa9763303e056c9d14e1781da24d2a60d4c1289d4ebe1cd807f2a924ebcb25584f92666afc2f498372bf2072c25b9a0f2d1248a412197552ede1fdc40188052a2a1f1c96e8935309e5e0470b9518a90b438cd079abf12660e6c26898272ede1fdc401880520265454a4287c4aac3438c499956125ba5c2cbae9abf16f63d14557928f25662eec96d8c4b201645948b08caf19ae40e4da096f11a524654790948b336e3fdcaa492791932459c5969817320e60fca4698f334623184b7f94ef270e))) (q (ReplayFast.packedGroup 6 0x4a542f48e79306e227444f87370e72312cac494471266402cb93986d127e438c68b8d29357e2dec94792b33576641c7b28c61252a5ef47a28581302a5564bc45447abd6694c419883728915976a7f95f9252a24dc2ef933f306e57ac332965cb44f24cca7f95f91eca24ec94a97bd007a689c2f498370e4e1cdc39c95891cf2595444f82f31f3a04548e081b3343a16bcb2e4e798bd260dc39b92950e725624c1a8e792cb9689e7b2893b08c661b449f554d9e0a4a54aa68937344e1cdc39c90df20e9689eb939abf16f655345968f8d25662b047c099071e8a3d9449d92951e0a24dcce4893f126a24cc65780a521c6345c69485df19ae01cc0e8916518c25ef4d1398370b06511cafc8aaf2a6663a43e38c4b22125f54c66913b0fb25bfc076998b2b7660f487c8f392b422e3c84b903529025cb47da92692baa3c3c70e90cf09723a02ce4c89f237e57acce4554daa9a24d29bbce4f26ed5536499803d00e66bcc78292952a9a3c1494a858321be4064798554d8f8e553439c90df20ea3cc6b939abf16f624cc0398ac135524acca078aaf1e62641cbde80a5291260f47c781d1276e345c7b28c61252a2cbca9997d528fe24ccb93803d00e60294a4491df03a23d94c36893f24925c9c49997bd1b9637247b2893b127e653cbfa81512b4a3e74a5a8937007a118c991988d2b3650a4a5985810b06437c49a804f223a1acc77f82a528121cec7fb92ff1bea3dec9c55429807a118c99194291fee6b246fb5429a8525e0449a54b5926e504c49a5249a492034406797f5296951fec36994f257634a4625929d2f114a5694a8f6512754a56b939abf127241fc5bd8b91252a24cc66b947f168261b42f48f651e6a24fc6948c611fbe438c68b9a9d195e6aec9b18f85253a69a487c9727357e24e483f8b7b1e6a3f7c7c297bd307a07145c889330b06160455789352d3a548c7df90cf1896674cb7453b5b07e4462d4ec939353a1cec49980391c5e52cc9da99a11ef6540ad4ec329126600e4b93947f30da24fc8719abf16f62d0479a8fdf1eca31846948cd722ca24e483f81c517223d14d4e880510065454657916135764c1cc2487cb26c62abc6259109320a1f647c284b905e65bfc64c9a072b76612c867984c9c5f38bc4995a9da8fe61b4694893f1eca17a45a09727329e24cc6309109189637446e99391065200e4d5f8b7b1e6a3f7c66b9165127241fc5c88935158203b40229a9d353e4d8c7c296ff2b76476cd5f893920fe2dec79a8fdf17226a7c9b18f852dfe3d148b08caf22ca24cc1be8c9930962abc9c3949325fa433cc4251db85e6476cb2f80a701b2029406d9ae7365951fec3697bd28fe3e74b938939038a24cc49f84d108c604c4c208f472966160c2c0893521be013ca6f8fbd0432655449a9503239253b41c496d4b2ab3bfccaa82c700663d1477f9a05054a3bdca044f47927e51fcb938939038a3d144998f472cb624d4c588df135923f4a6f8cdf11f3e03643ec94eca8ff5c9c49c81c5042a61b449f825f28fd681e6e88dd32722524c9418abf340e4722717dac91fa624d2c82cf45126600e46e987f7100a641449f93070f8a1f2caf587d91e0a0bdc1ac8e2f1ec244141a55307a4c26a7449a4f47af7a24cc7a38efea65745849955a679e8a6d24bf692fcae4f3d1483986b125d565265968f8d16f64acc49b9a59320e460c5a09948af7b683cbde582783d226240f95043a876410ad52cc9922315ba69ed96e8af734584bdc55bb995e56ea88cd3db2ff26b5c88c586d926a6afc7a29161195e61b43fb9aa5304e318449d97271682699c9838b91127224cc5bd907f1e6a68a466b9abb348a667ccfa94a126c6442449b8b2f0e76345c7c2916525065bfc95494f52a7961b6d5285e9117661b462556e99e8a5ba48b092a935e258b2d52d587260e699c49980a92c7e3f7cb938b41354a2eecc1f929d304e69a449c82611fba17b466b8b7b18c224ec45d8f45195e4584d5d955b28765774ccf97d9294260dc49b8c4b1a2e1ceca9ed3db2b4254f2c13c933260e699c49c98270bd26592c13c26101523f742f69860ae4f5c9c98389392c663d12a50da67260e24e445d893329425f64c135727b4ce5c9c49994a1126e504c49a57278bd26594c469a67260e24e4499893504d61fdcb9399f534821cecb2a873725f212dcd4a949120ce69946e7967cb4cb24ccd4a8f451f3a3bfc8a49a6523920a44a599515032a3c1cbbf52f9a60e24e449987f733ea24d4b939a412caa1cec0278f4525f25284caf8f77126e43ccbdd8f9d2292447477f8e41033206748e2567dacfa43e2d33d53f1e894c1e7a29307252168762f486cb0c494c1e7a2989712664c1c0569a1d333e24dc0a8803d0fee699c45d8f3d341a47148948197213a57dcb355307b43a667c49b8151126600f40e59a67260e24ec45d9ab30e721cdcaf598352caa44a4d29916f12696aceccf89330fee22ecd598937021e4972d59dab31e12559ad0eda1d0e76699c3fb8f45249a559ad0ec5b5121e6874657958716f62d0479a8cd736964c1c49d916534ce318445d8f451266345cccf9897126e2cbc79e8f8d250661b4d1f9aeb2ffe519462591092dfe24d4add95a12a7a4f6c5579962aa7b42a468b8f4522c232bc66b958722ca24ccd7893872baa54f4d9597ed1a4e5fe464c99472a92) (q (ReplayFast.packedGroup 6 0x649cc0454c5b48a24faa34d0df126e51a4b9399c1357e41942e8893509725aa449d9643085a24fc49997812a9260240f75469b382437c49b906511521744c5b89352d5224ecb93964330921c9ca34893f1266160c2c0954906fa531449d954908ae6afc25c82c5292a4a5c85f804b05c26024b258e0f28455316a628f431e0e630cb258dd52b8d383e70781eca1bf6704cae9848b3835aa449d99c12e4e6c8cd22893eab8f5c9cae38938b38324dc45485d1213e1f54c24989f0e4e160c2c087e70fc2670486f88b32d2e5e9cac190912d1a485c758894ca62f24d498b99a49daf53541629abf0fb21f5476b96af2e5e24cc191832726fe62f401e84ad1c6e6bcca27807904b6397c77f531792665c9ca8289349ba3535421d82c5357e07146e884ad043207bca7f9449262e568a6e8d1c9037206d41948dd31ba2373cbe3952f355e59bc1c3974d0f463c528e8ceed1681507622b8935283a47440ff82012a8645faa02d405364a4e1a758d0b90d8e3ac42ca9a2d2c314b269648dc72d59568e9a297deb0f3312cc3c59e799ae24ec630916533cd506e7a2893b2836494cc3087311e0a17acad1564da1b6517cb2657c5858a5f1c227841d2f8a513cb3782f2a7072dec9c196269ecb13ac7359228a49713ac26692a2a5ab4ae495656cbab96345c85496cb25aa492a94ac43535296bde49d893300e66bccd7b57bdb44a579ab93d727357e2decbde8f4512664a547b2893b18c2459481397f5168261b42f48f35127e34a48718d173426512ca5985830b02406455789351582548c49b8b2f35765a74a0794551896442401e995d320e4aec64c96ff30964cacced8c4b126624ec8b28c613322658c9ed97f919ae699acedd9db2ac6648c1c383890706664c8e49707036a54daa25d7272fea61b449f90e31a2e34a4d5f8b411eca24ec8b28c612f7a3d14499944b0e4e312c88481cb19ae6a946e88dd92c1e69fcc1e8c9922c26aecd5f8b7b1e6a641c4999487171e4d8c7c29119219e2abcb4e5aa59266684cc36893f204e3d94bde9aa524c260dc49a97913245512ea2587c4b54b676c49a5a7f897269faa25d727357e498481397f530da24fcbde8f6534264c1ca25960f33223764c1e90e31a2e34a45bd8b411e6a24ec8b28c611e8a24cc66b9aa5195e6aecc249907155e5a74a438c4b22126baccb38b8f219e410ad52d72724c2409cbfa986d127e5ef47b29a13260e512cc1e8b4118c224ec49b8b2f35766afc5bd8f35320e335ccc8986d127e438c68b8d2922ca3d144999161250624d4c248aaf3156658cd75946518964424d525a13afea3d9449d85e9342623044598cd70e765c9cc36893f21c6345c6949abf16f62d0479a916518c24a54bde8f45126632bcd5d9907155e24d4560969d281e67743f08e2f2a9a3d9449d92950b06160480c90df348d38be71787c7309260f487c87d7189644245c7915f201657048679789319a410aceecf450e763d9449a9295155e5c9cd5f8b7b2fea2d0479a9abb320e61b449f90e31a2e34a463097bd1266627c3e287cf33ba312c80c87d929da402cc1e9788afeb5c9cc36893f21c6345c69485e9204e55347b28c6112764a54d5f8b7b2f7a24cc49a8ac1281e013cd548caf25665fd42c1858120322abca918937165e5c3cbea8f95189644249e9932336126574a328efb2cb2335c7849ae7171e54541948323359e440cc1e926926ed5fd67b2893b126a013cc36893f204e5534b9397bd12665fd47b2986d127e24d4b93893b009e17a4aa697bd113e072c989873b1fee26747179acd28d268840b198d2a6274a547b2986d127e24d4657893b009e409cbde93132e4e3d94c36893f126a5534bde8f030e7263a4a7b96751df6043491e5313a62619942b48e7b341e09948c88b2d29120544d1392f69cf75c9cd5f8b7b15826aa49598f81320e24cc94a8f45126a61b449f90e31a2e34a48138f6512764594bde8e7b0cca60542b49a0f2ab26bbc5579533232244ec62597d501da402cc91960f206e3264d3c57f5926e4c8cd848efb35ce5fd47ce53138bd24c4cc615a27a04e3d9449d97bd1ba637641919a27340a013c49a5a05a04e3d9494a97bd340a3a2c49f94952d766722c1bcf450fb21f2ad13c93b1f3a5372813cf65127657e481385e93425409eafc8f651276459463092952e4e6afcbde8f451266409c94a9a270d963d9449d85e92bf260dc39b8739341e61b449f8461126600f4b939abf2cba5534bde8f4523ba510489d87d906f20e0cbd285e9306e1ce439b97bd0b024064c43983534a616bcb2a8f77106620dc7129a1caf4b5e940e5962f34a63ddc70581f3095a38ac8b4562fb6721f2c930962f0be6188484b90071f3a62f408a9826ac5f57e4b1782e305b6401c84b8de30c4245648e0922f022a3d04ab45027926e2cb42ef889f204e4cfc7c6983730621fdcc4395eb1896442449f8d290cca605487184632ab24f6468b8b4134b24cf4c0681cb155e4a0ccb396ff1cf22d0466b8f4512660df464c984b2656568481a972d2baa6d24bfc996327b539e673c8c990972448c81b9973126939e6b7f9abf27b22d0449f90e31a2e24cc6948cd71e8a612c99595a1206a5cb4aea9b492ff2658c9ed5a279eca24ec231986d127d59767b2893b2cba118cc36893eacbb24ccb2e9a27155e3d143ec94ff2bf2) (ReplayFast.packedGroup 6 0x41968328bbb357e2decd50960709e2506cca789331e8a61b48b2872722c21f548d1893f1a5250346308aaf21c624d4560963f28824efcd538d172ce23264c839a57327e60fc6579b28ac0f4194d5089352f6e653c5609abf3542419449a97b70396581c2f68933281e61b4c3480a902a22d04acf8939171e2decd5492b31e8a6aecc8393631f1e45945dd983f127e438c68b9a57195e3264694916130c231845579671354e64fcd944f8f995e61b46948f4522c21c9cd5f8b7b35524acc7c7906536962eec66b893b26be66cc9f196e7155e524cd745aa1926a24ccd5080af28de41940e589373542370c9298933015e59340b888a90bda63fc49f8ddd049a6afcacf893922662eec5968f8d2b9e6964da58b7b16824a0cbf392b3320e60fcd2b8c991ef24fbc4618e6f30213de6acf89391e8a45845969283195e3de26eedabf16f62cb47c692b320ca2eec49b9aa11b86494c49995cf34b2695cc83983f36962d04b2681711e8a4a0cbf395fd115217b4c7f893f21c6345c3ea91611a52377405791651b8a3fdc78184ed09d2402411d91632a46627cc2495f91d4251bc9309779217232648418f4931261e841929b20ac9b370c929978112696a864999abf16f62cb47c692b3126e4194da58bbb354224f464c91612c9a13c4ca7986d155e24fc69498172e1e490cda390e3126a641cd2b99671a2e59c4c9f8caf32195936d50893d22c23264d5f8b7b165a3e349598937115241940e59b4b17765934c36893f1a526d1c87192311a2e2d04d5d99492506695cd758f2f2bfa32bcc799723195e6afc83281cb127a6d1c9189abb36962dec5968b4125066bac5dd8f2f1f1a4accd2b8fe52266652449b85d522c23264992893504c224e49c88f78ae475c8c7bc985d33cd64fe69d881f327d4e469f798109ef357f4c79893b18c24594c36893f21c6345c6948b2d36962eecd5f8b7b19ae3de4d948d391a76545c207887727223e6cb9097fb171e567c55f8edeac9b6a8449e893720ca072cbe3964d127e0eacc5a94ff127224d477696d301523cdc0b78fe523de095c13393f12c9a24fc83281cb075624d4b6994ff127202a48f78f371dda6a8449e86f10faa24dc84b90070fca4fbccd985352d494fc69f898111276401c162944f01a65c0477d8457208e18c4316862f292a3f0cba690790fc265fa77dc93b058a02a477686212bf2411c1538efb00e644eac08c93d0de21f5438e87e533666044b52cf012d4a3ad4cf55007926a41940548fe504ce095cb26893f03965b4c0b798b52f8e24ec1628457289e401cd7380d51df601cc89d54ffa0ca567c49a564db54224f437887d520ca072cb2694ff00e6379cb4c90b921824fa4acf8934a7d324dc3d093e920ca01cc3ea86f12892436c45489391e1e14cc49a85b524a60b14d5f97c7126e072c77696d301524ef479b947d1fca47bc31291af1c663d94afc93c722553c3e49c89370f424fa4832807324a60b1403c8fc31e1e3e7449a8eed2da602a479b947d23de3d44bc78e33208d379e6f395daac9b6d1c83281cb126e22a4d50893d0de2593484f959f1269427e49c890f0b6a4194d5f8fe5226624dc0e59a5f24626a8449e87d5213e22a4c6c893d0faa24dc86d8eb521fa4fa445d8624b1b307ac7bb98d923ca3a2474390fd2412584447787412d414f1ec5e9046ac9b6afc0f7916b2c99479649c890f0b6a24dc45498d923ca4f1c90d5aa1a0ca24dc0e59abf00fe0df4ca39037285a6a848228dfb30da525c72e9abd20ca01fc1be90373542651c6fd986d0756579c0548934b57b6af47f295e71cd60e847ae928d28896af605489349bf7072c49f9a25360e37ec1245aa1b57e12e445481cb09e24024c3685d5127e6894d508934a08b6afc0e5942d208a24fcc36949703f2093cd5e816f07724d22832d065348a24fa832d0652d5224f4c558934a0cb072cb54893d357e5c9c1d584b9126a419482a90e5224624ec162845712660df4393842d363e5e047d0949d2b36648a832c93720ca1c748be977135bd4196b54893d097224d48328e7f090a24cc1be921505d2453273fd6a9127a24ecaa491652e4e24d4ceb8c6109a22e3cd5f8b7b165a2b047c093631f1a4accc8384b91cfe32bc7c7893720ca22a42e891831936335c8a983492c861c9c4998d29365e2abca99837d1f26659c86b9b1f253a49a4d348e4f28766b5cadd908927da4e1caea8f29256a474495b8cb72b266674b4f8d16a3a36afc5bd91d124e539fe73f8e82a24724dc8be871d2ee26b7a8d6c937235a448ca3856a9ae4e5aa449d82c5338212e4c5b893520ca51a4a6283ab08ae5524a268939324e437c27899eaa1bf62dc49a90df126e22a4ce090652e4e5aa4a6299d712660df486b94691276552422b82c5289a24e436599270756498425c973b127224ec22b82c51e1a518c2b39051292a42dab9dce83338262dc49a906528d25aa449d94c52a925c9c22b82c5289a649c49997c7260e675cb9d926109723f0ca3b84f12d5224ecb9394c508ae0b14a3498b7289a24e42b4878d12665f1c49a99d7260e5cecce083ab21be24dc93084b924521334c5e9007212e4ca482987231e8551deb93845707560b14a3b9571317a073427584cd1eca449286bc9370ba23c3c86b8fb5007e4782741c9371152174474198d92c32448e7bb9122b24f)))) (q (q (ReplayFast.packedGroup 6 0x24e45c79691259a460cd50906518966afc5bd911b276649ecb0795592f7e3df4d89953118bd4b3696692d134e24222a37c1cb09e202a481b946f2da65b140b78fa0a5ab629c49f55cbab964b54c538d28af7b6a8449f83ab1a5245848328c4b2dea3e1cd5f8b7b16823cd48409907307e674cc48900b291a63048c1940f19ae6694bde8939171e3264c7d8caf2f725fb4cd995d51e52617cd3892d527c65c62bdbc4f1354162aeb4598ab2f6e24f2ce7c705118e243c2da99cf34295eded5097b72f6641b42f4893f2d8e3b5cb1955bfaf3e56fab63c939118e5b1ab45cb412d16419462596f5357e2dec79a8ac12102641cc1f99d320165234d508cd7127631848b293db35e26304c0e97b731563264bfc8e572baa3ca4b0f985b238e2cbc8c185d130ba1b2cbf991833542419449d82c5357e5f1c5bd972f065201148e481b906f237445c797fb2e425da422d838921055fce93497212ff654145c75269a4d25fccceb9395127d471e5a0906518965bd4d5f8b7b1e6a2b048409907307e674c49d916518c24f6cd78900b291a6304c0e98ab19ae3264bfc8e572baa3ca4b0f985b2ef2471c01e9aa108765a2c557940f2f7652a4788993b2f1a108422d929f2f8a2e3ab0fd06512764594b7a8c4b18c24f6c64c97f9127a4584d50843b058a335cb0f92b921526a84bdb893d0fee625cd25873920ea4c5cd5050a9a1525f7ccb596cb25a232bc96650a9a1523df4d5f9aa120ca5eec01e843b058a335c65792cd25a2572cb6592ad096e0e84d319a95266e52dc69352b999ae419449d91652dea312c63093db2ff2587c694985f25724ab49688caf259965ae01e9abf3542698c99b4dd1b54224f476b94d5357e5f1c6e891c90372436ccb5581dadea41946258c6127b624ec8b29abf19ae24dc59691832ef2616cc0e8e572baa3ca47e98937165a41948c19abf2ef2616c8b09373158224dc596906523066afcbbc985b2dea312c63093db12764594c0e9aa1155e335c95a83ab2fda667469495e712764194aa4893735420eacc04906506fa6a841629781006610b420d81cb314a0bc2c04d809312e1fdc1628caf33ae0df403f84b90baa227c5968aaf281e5e44d2590d724d21ce4aa2803f235a18bc889971d27823c3476799eca22745848c19065127645946308c4b357e2dec66b96cb25a2444cba38b8f237e6ce4987554586fa01fc8a655e78152579accec93b20ca6a84ceb83ab06fa6afc25c9161126e175444f9183165a45946308ac1281e312c5bd8cd730be4ae495692d1333a24ec83295493542675c1be9abf097224dc8c18b2d058a4594630940f2f8e312c5bd843505325514b8e971b301232bc934924b250262f45c796851f31667668b999d2f7a34e469d97910396387ca0b92691f6a18bc65791ad250200fc5c799a121f14ad6832837d357e12e48b09183354224ec162916518c2503c6258b7b19ae24fc69390a90fee4ad47708cd72fd93b86c2f8ee1255a10d4d4a82992a8a4b44b8d9269195e5d1c940927f171e5254714940b2d0a56a29b9cc9925453f4e49e8c9b06fa40dc9518fd326e541d649c961520e94a8e66b96f520ca312c63093db12764594c0e961f35420b140e584f1195e4b3496895cb25aa349c694845734f65b2c951922d31de411ac60d8c120b94d26d509547015213c40e582c5357e01fc1be9037285a4d24cb890cb04524354c5c56f5adea2cbcd5f9a5d36962d044998aaf32c564ee49d82c532756976b7a81cb126e24d4d509a0f09e20994d56568bad1624ca6e6c93d06fa02a4d5f8dcd354213c40e59aad34ba4e1406993f6adeb6a8427881cb230624d4d5f8b7b2dea24cc5578eed015247bc9df9a5f16825a74cb19aeb165a541401e8b8f219e4eccade893b24a61cc4d7b55bdb5426c8c49f890f0fee22ecade56f592726a842788ac1126a6afc49995052de96546d509abf20ca5f1c25c9950a18b431496456f5965a3e045bd8939172241fcb7a93631fd965b649d8c6130f16546162803d32a265b2d50c935354224cc49b80a928825c9ca0d8c99328e24cc0549aa1126e5734c36893f34f6504c69c8d3b21ea50d4c1e840b2cde06d48e45413ae4e2eecd5089371266504cd5d9b4b357e2dec5978f4516824a0cbf3906518963e349599907307e6adc80595fd30da24fc8718d171a5245847ba977931f5651e49980a92ce16a8649a89332e4e6a84ca38f7706fa6afc0e5942d206e01fcc369a250baa227c49f944128de59c48ff998b27aa45346fd90cb01de03c48d784ed09d20a548b8863328365914c5e82a521764cd48b48f1705ae648ad50d727039624cca0d9aa1126a6a9c9da916f032a4724b38983ca76b5c9c64c96452c7e4194499941b18c244248b29b4b30da34a45dd8f4518966afc5bd8cd716826aecc83983f30f2639c9da8f4520ca24ccb93941b2c8a31848848c9917766afc5bd963f320e60fcc3c98e7354e34e469d951710ee24d48b2986d1a52312c66b97b925fa5fb4bfc93db2ab63e6cb739363171e601c0bd81792e724724c1e53b5965a4a0cbf393db2ff2395cbf692fcb54f24d4b938c992c8a58fc832893328363184884916530da24fc8718d171a523d148b08c4b155e5c9c5dd8933357e2dec66b8ac1277e6a9cc8393b4a86b34e469d94352a2e531c9cb93ad36156a8649980a91269) (q (ReplayFast.packedGroup 6 0x24d283fd82b126624ec0df92792c7a24d2805c933305641cc49d8f0528da345c694893f1722312c8059165195e3184ac3907f16f62eeca6f8dd31bb2375c1529923307a65d455f8e4b1c8a5f4c5968f813546556cb7f948d27b66bc4a0292b12eda48ecd5c972119ae49f2a6fd82b126641cc49d8f0528da24fca6f982b126624fc0df8039215a5b64afd963d1269537e17b82f3268a5954a6f93072332575c7a299a512693bb67768932aedb24cc86d976d2bae47aa8ccd82b12663c2cb2a934520e6561c0df9199108e4d4441f8ea71d463ddc9ac8f01333201fc0f583611e8a669449a54dfb05624ccac381bf215a5b64a6f96351dfe436cc359738a9bf60acafd893f037e04a4a6f8934adb360ac49981bf2b0e5b64ae1893ca8db24ccc15893f037e561cd48946d263a4c9c01c9a4331fa404c86d95d0b05724d4499982b2b0e453449e807f28a655e470e54539272548486d9452a29b4a4449c582b927260ac8a65029a0525f828a6c933229a00f47da9207126d3ed67a28fb533ae24fca8589392a425f848178faf211a4afca884fb5926624f403f80a91f6a44ea8a6c933127a0df403f914caa1724cca85893d06fa01fc05490cb052a3d1449c94d9126624f414a837d00fe24e4a908e4723d6436ca2954d99276675c162893f29b26cfc49b4e47926624f414a837d1e8a391c957803d240e24daa85c933127a0df4054950aaa23544449f561da74e5872839d0732d1e4432839d0731ffa1604a6b893d221a481c49b9aa12395443688690730b02657449b91fb2e4e24ec49a9781221a3ff4ceb8fd7295a24e49ce8f4d209d3f5e499910d20e624d4a59837d1f6a3f5a8fdc93f23f6680a827c93f127204a48279676a21b3ff4975893c9ffb1ac483954a7a94e24cad5fc93306fa6afa7d6cfad1ffa6a848865abf926624ecd5f9557126e61b4cd291fb27563f448bb9a02aaaf24ccc3682c5087600f417d83231f3a3ed403c9556b57f24ccc3699a527563f44d5f957b2a7e63c449e8fab32c2680c49b4fab926661b4a9f893d051e0a547d5976d2a4a24cc9d5986d334a3f44c78957b3405549649b9525007a3eeabc0c93302e25e0293edaa124f96bb6d509aec9fa36a847e85073b54241ca739daa11ce55f76d5097dcb2c36a84cb054adb54252b2b29daa12ca545ded509176a4776a8491d5521b5425482d9ddaa13675480ed509202b67f6a84d9f5913b542644a808daa120215f86d5097e0b56b6a84d5a58f1b54263c2817daa1205d69ced509a72a40f6a8490351fbb54247ea7d5daa11f553d36d508f4caaf76a84abd54d7b542535acc4daa13311465ed509196a3336a848cc58d5b5426352ae1daa12b8554fed50953eb0576a84c15576db5425db2b60daa12d814baed5092eaa5236a849485453b542514ab45daa125d540a6d509028b35f6a84cd74fafb5423eba9d5daa127554e9ed5093a6abaf6a84aeb519db5424672776d65532be0bcad50c93512666a84776968aa91b5234ce995baaea35d4449e5405995e5012b45c93335425a2c5dd9a0f039613c48c5893b20ca2cb45978dcd2a0a6ab4d9185d1127244cc133893f2b7a243cca888bb25161fdc2da87a13556481431290b910c640ea832daa120ca462c49d968b341e2eecaa3843b007a0574a829b23127224fc48788bb2c2a4fd433186b11daa680cc0d912eaa8f462c49d9abf2d166a84aa384f103962eec49b90c5126e462c49d968b341e2eecbd19161126e5bd48328c4b231631849ed893b22126afc5bd8b411e6a2b04840990730c65a2cda59aeb28ca674c8b29af131826a8427881cb341e2eeca0797c719ae0eacceb98b508ae69ecbdc93492baa3ca464c92a330b62abcb38960309a268642c185811722630cc4b87371e865254a0e5671ad162eec0e59abf354213c4c5a83ab231624ec83299d734f6115c9a48c6116f62d0479a8ac12102641cc319b4b35d65194b7a8c4b27b64424ce9916535e263048b09a0f19ae5ee4aea8f2919322abc951985b126e1744162940f2f8e24e45c786cb2ce21cdc39c9273318663249348f9b0ad25824983879d0f2959c60e59abf354213c4c5a83ab12764194ceb9a7b08ae4d2464c91613696503c5bd92a330b62abcb3892732c1e5be2bd1c93f11765e8c3fb98970e7241d4b0186b1322a5452862c93d218a50b4a4b8e5d237e0eacceb845734f64d228dfc939127e58548df9a02a317462c49b968b177640dcadf893ca3176a8401e95051272462c3989b2335ee494a81bdaa109e2072cd079abf20ca5f1c25c807f06fa431481b942d1272462c1d59b072ffa0d1c1a4925328fa0b14bc098bd260a614c7fa568b95822d04d509abf2d1662ac49b8b2d23065de4a3798ab126e460cd5f8b41165a5de4560968b155e5ef4c5589372d166a843fb93bd2d1662acc538936a77b669427880a912724ef4ce757bdab7e5ef2a37c93d09720df4a378b41193624f45968937155e503cd5081cb195e3e1cb7a9065189663ec65b9183281e6afc66b95933272330c6629a090f56449c3d8992f27066afc03f84b9281e6a8483297c718962dec83f94d52236632c5c898ed23160d4cd41538392722e3c9c14f879f0e4b541d597b734153e1e66b906518965bd47c39abf16f62d0479a9081320e60fcce9989131f6395caea900b291a630479495cb06fa) (ReplayFast.packedGroup 5 0x2dec2318b411e6a3f7cc1f996d31ce345cda595f92fba2cbc7c69a3f2ab65fdc72b92b12baa5fb4d76553faa7e24faaebd0c9127a4bcc398893b08ae54fc49f50c9a19224ccc15958700fe4bcc39d81bf0e621c9c49d837d2bae131cb61976522d60a64cfb821331d649e48a49735088a0f1499a893f357e24d2aebc93330560df47a2958700fe06fc9d395d71eee24ccc158f4506fa0d8493c94a7007a4344cef9a8f1dfd3dde70e81eb33ee3ddc815803d294d4cd64cd84612669529eafc97dd126d4326c15893320e6561c0df90c900fe4bcc39d84210e621c9c21284131276529c127845b06fa583412a958b289e56749a294a3126e07bca2f90db31a9529e499807f294e4a52979c73125e55486a909028a52b24ccc1581bf2b0e4a54b9a52f3a5e654fcb1a8f44a5e724ccc1592f31a2e1ce4739873734e624ec6308727221232bc39d9073037e2eec49f8d29335e0df496e8cd7127a32648b095c32bae57ec49a99a52f566494b3b963f1f3a3c2c9838fdf2c1260fcc3c920327ae5164b588fc4b35f60ac49f87391ce666bc39b9a7312761cec0df95eb06520c8c85696d92bf658f449a55eba5e639ccaf587390e6e1c9c39d94cb126660ac776893f34e624ec0df94d72b86575cafd8ebd268a49e4b1e8934a99758d47a254a3b05624cc1be94a3299558d6c15893320e6669449a52f3926a60ac499873b0e721c9c739873734e64bcc49e8c992c6a34a449f893b18c24424657916131e641cccd79a912b0e2dec5dd99a52c1258fc7ef983f30f25ee4d5d982b126624ec82382a504c206fc02794dd02623eb4d5a90830426086401c938d071259bad5dccd735765754aad9263202a5fdcbf6566facde4c72b1ad82b126641cc49a99a530d94bce499982b127666bcd399a912b0e06fc1be92f3098e0a64b619765126e49e417c9635226a0ef4cf788bb348539cec1589331ce656e4754968b1e8939ce499982b12763184393910918964594657873b20e6561c5bd8bbb274e39cc805837d342e335c49e8c9924c24584c79893515826a3cd4599a52c7e3f7cc1f98792f725754931983d35225374840986d2ab634a49ed97512029402ec1593a71ce61cec0df893b20160ca419190ad2db257ec7e8893f2c7a24d2c1ecd172a7e60f46949912b52324ccc15832506460c9c1949587037e6a44c7e8f9d21b6130c25e919d232e68dcafd90ed127d402e9d38e730e4e1cec805982b126641cca9f8f45334a24d2805c933305641cc0df893f20163c14aeb96c11e8a38442138429075a6782782d82b126624ec782946d127e574483f94df00720bcc9839198a9bf24fcc1581bf2c7a))) (q (ReplayFast.packedGroup 3 0x45946258d292fee4f6c72b95d51e525d44d9d582ba0e643244998935015260ac12f96531fc16696c15893320e6669449a53a7926643249d3893b0fca6b84a59961d126e00f485554b3a19252cc3e253a7926660ac83993a721926624cd28934a74f60ac499837d2b0e01fc86481bf274e3d14499982b20e6669449a4f459e8a439c70e965532be227cbae94bf1f2e0a3cb1b90c31f6d3d164998f4521ce0d84bae50c9a192575c393873112761cdc39c92f30e7624ccda095f92a424e9cbee965f2ec64c0c9d19a9122914326aeb87310e4e1cdc39c90c9193224f497990732a4254fc66b8933127631848848bbb2b0e) (q (ReplayFast.packedGroup 1 0x60aec1599a5202160aecd2982b20e62d04a1793a7127a4a4464c8bbb2b0e2dec5a08f35320e60fccb6986d19ae556c499893d127631848848c9931ce) (ReplayFast.packedGroup 0 0x10c9274e24f4cd2982b25d66184bcf8ebb1ead)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400082008840000000080005000000000000000044020001820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400082008840000000080005000000000000000044020001820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400082008840000000080005000000000000000044020001820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 60, 77, 86, 90, 156, 158, 175, 210, 215, 219, 229, 235, 250] 0x400082008840000000080005000000000000000044020001820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
