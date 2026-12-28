import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b633c668cb)) (.fork (leaf 0xee1bc33847) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3d479873)) (.fork (leaf 0x1c22844f89d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f23646a899)) (.fork (leaf 0x15e27c4888f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17e2dc53897) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21d439855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1de2c45782f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b22e44c889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb6565234)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1be3446788f)) (.fork (leaf 0xde1ac3382f) (leaf 0x12781e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16a2744c895) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1722dc5a8b3)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1b235c69897)) (.fork (leaf 0x20220430841) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1322240c809)) (.fork (leaf 0x1762d459893) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17a2844e81d) (leaf 0x13e84c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xc6d8623e)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba3446684d)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14e29451883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1a228448889) (leaf 0x10e615266))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1de33c5788f)) (.fork (leaf 0x1822e45b899) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x6604c)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xbf57723a)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1a233c668c9)) (.fork (leaf 0xea1cc31853) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1d22a452889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1378be))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1ee3cc6b8d3)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19623445883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xce12423843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16a2cc52895) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1be2844f89b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xce595242)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 4 3 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 8 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19a32c6288d)) (.fork (leaf 0xf21a433849) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1822844e899) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be36c6585b)) (.fork (leaf 0x12223c46889) (leaf 0x1338b6))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xee1cc33863)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e635469893)) (.fork (leaf 0xf21dc39867) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x2023c470881)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1762744d88b) (leaf 0x125643484))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xba56d236)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1de33c4784f)) (.fork (leaf 0x10416f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x115195) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1be35c678c7)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ae34c63897)) (.fork (leaf 0x15224444809) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7a0d40e815)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1d239c64869)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xca58d240)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 7 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1da1b43584d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1a625c49883) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1722d44c839) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021fc3b83f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x640a813024043084)) (.fork (leaf 0x1e22c457891) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ce38c63867)) (.fork (leaf 0x17a2744d81d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xc357f23c)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c234467891)) (.fork (leaf 0x1e61cc31833) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1622bc558a7) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x202384688a1)) (.fork (leaf 0x1422644b889) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb255d2b8)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1c23646b899)) (.fork (leaf 0x19a2444688b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xba14426845) (leaf 0xda1ac1682b)) (.fork (leaf 0x17a2d452835) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xd1d9c336)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 5 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 0 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 9 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ce1bc33847) (leaf 0x124898))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14227c4c821) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ba36c6585b)) (.fork (leaf 0x19e27c4788b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xba16c2a853)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b6354698c3)) (.fork (leaf 0xea1cc2a835) (leaf 0x12b826))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x2023fc60881)) (.fork (leaf 0x15e2ac4782f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x17627c4e89b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xb8569236)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be33c6588f)) (.fork (leaf 0xde1ac2782f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1aa2744a815) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f63cc5d8b3)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b235c63897)) (.fork (leaf 0x14624c41803) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xba1340e80d)) (.fork (leaf 0x1762dc598a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d239c728a9)) (.fork (leaf 0x17a2744a81d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc8589310)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 6 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1da3344684d)) (.fork (leaf 0xe21b43582d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c629c51883) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c23746d89d)) (.fork (leaf 0x13625449883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1722dc4c839) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b235462855)) (.fork (leaf 0x104a07) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x79072)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de39c718c7)) (.fork (leaf 0x1422744d895) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xc157b2f4)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a233c66851)) (.fork (leaf 0xee1cc31853) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ee3cc738e3)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19626c45883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb212423809) (leaf 0x14227c1081f)) (.fork (leaf 0x1722d452895) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe3bc738af)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x122894)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 4 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba344668c5)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f63cc59873)) (.fork (leaf 0x1c22844e891) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f636c6985b)) (.fork (leaf 0x14224446889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722dc5a899) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b635c69853)) (.fork (leaf 0xee1cc33837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x87)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17627c4d893) (leaf 0x13b846))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xbd5732e4)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021c437831) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1722a453889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16e27c4c897) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1be36c678cb)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1922a444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x103145) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x121812)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1a233c6588f)) (.fork (leaf 0xe21bc3584f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x10f1a5) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1aa2644a893) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc214426811) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x2022043f87d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x12620c09803)) (.fork (leaf 0x16e2d4598a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1422744a81d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc4d82302)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1a233c48851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1de2c4578a7) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ce394718a3)) (.fork (leaf 0x1722644a889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb4561234)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2744680d) (leaf 0x107607262))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xea1cc1a833)) (.fork (leaf 0x1722dc53897) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023c4768b1)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x123896)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 5 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1f63d479873)) (.fork (leaf 0x1822844f899) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ba36c6985b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xba15426845)) (.fork (leaf 0x16e29c4b837) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1d439855) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023fc78881)) (.fork (leaf 0x1de2bc558a7) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x13e2744d893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x11b806)) (leaf 0x10f1bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3546685d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x114621440))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ea3cc5a8b3)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x14622c41803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x19222424809)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17a2744a88d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xc758730c)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 2 0 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1da3446684d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15629c51883) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c23746d8d5)) (.fork (leaf 0x340580a012223846010) (leaf 0x134838))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722dc54839) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021e43b839) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x72064)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d239c718c7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xc05792f0)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e2344678cd)) (.fork (leaf 0xea1cc29833) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1d22c454889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1d239c728e3)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c23646b8d5)) (.fork (leaf 0x15623c45883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ea2d459835) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e23bc678af)) (.fork (leaf 0x13e26c4b88f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xcf597242)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 4 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 8 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da3346588d)) (.fork (leaf 0xde1b435863) (leaf 0x12581a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f63cc71873)) (.fork (leaf 0x1422744c821) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be36c4d85b)) (.fork (leaf 0x16224447889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x2023e440879)) (.fork (leaf 0x1822e45b8b5) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1dc39867) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x85)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1da394628a5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x126645274))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xbc5712e0)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021c43786d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15229c52889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c237c6789f)) (.fork (leaf 0x16e2644b893) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1ee39c6b8c7)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ee35c63897)) (.fork (leaf 0x15226444809) (leaf 0x130830))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x13a2540e815)) (.fork (leaf 0x1e62ec598a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1d239454869)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x10aa13) (leaf 0xcb58f240)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 7 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1da1b42682d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13a2644a893) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1101b9) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021fc3783f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e22c457831) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1422744a88d) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xc3d802fe)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e234467891)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x17e2c4578a7) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b22644b889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb355f2bc)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19a2344580d) (leaf 0x106605262))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ea2d452835) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023c4778b1)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xd2d9e33a)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 5 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 9 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da344668cb)) (.fork (leaf 0xe21a433849) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1c22844f891) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x20238440861)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b635469893)) (.fork (leaf 0xf21d42a835) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023e470881)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1762744d893) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xb956b236)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x115623444))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1da394668c5)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1be35c698c7)) (.fork (leaf 0x18628c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xda1341680d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17a2744681d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x120890)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1b43582d) (leaf 0x12689c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13625c49883) (leaf 0x110619430))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822e45a899) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b23544a855)) (.fork (leaf 0x1021fc3b86f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x610a212422843084)) (.fork (leaf 0x1822c457891) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee39c718a7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x11e88c)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e61dc39853) (leaf 0x129822))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1762bc5588b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023846f8a1)) (.fork (leaf 0x110197) (leaf 0x138840))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb155b2b4)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1b235c6a859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7e0dc17827)) (.fork (leaf 0x1722d44a835) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1de39c6786f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xd159b244)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 0 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 9 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da374688cd)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e638c59873)) (.fork (leaf 0x1822844e821) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f636c6585b)) (.fork (leaf 0x1a224446889) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1722dc5a839) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e635c69893)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x4f01e)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x17627c4d88b) (leaf 0x128649276))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x11d80a)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xee1d439863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622a452889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1ba36c6a8d3)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x13623445883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x10c145) (leaf 0x4207c0e81b)) (.fork (leaf 0x1722d459895) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xcd593242)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 8 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1be344678c7)) (.fork (leaf 0xfe1bc35867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1171a5) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1c23746a89d)) (.fork (leaf 0x1aa2744a893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1ee39c5b8a7)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be3646b8d3)) (.fork (leaf 0x2022043f861) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x18620c21803)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1422744681d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11f88e)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e2344668c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2c45788f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1722844c889) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb5563234)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b235c4c859)) (.fork (leaf 0x15e2444788b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1722d41c835)) (.fork (leaf 0x17e2dc59837) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023c4688b1)) (.fork (leaf 0x14227c4e891) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xd4da2246)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 10 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19e3346588b)) (.fork (leaf 0xee1bc33827) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1f63d4798d3)) (.fork (leaf 0x14227c4e821) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19e27c4888f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xde14427847) (leaf 0x20230440841)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21d439835) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023fc7e881)) (.fork (leaf 0x15e2ac5388f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e639c718a3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12263d272))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xb6d66234)) (leaf 0x3783f0600bd1682b04e03c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de3446788f)) (.fork (leaf 0x1de1bc35867) (leaf 0x12789e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba3546689d)) (.fork (leaf 0x1aa2744c895) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17a2ec5a8b3)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1be3646b8c7)) (.fork (leaf 0x12622c41803) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x15222414809)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xc758723e)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 1 7 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3446688d)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16629451883) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a22c448889) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e636c69893)) (.fork (leaf 0x1021e43b859) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x6a054)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b62ec4d893) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xbfd782ee)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c2344678cd)) (.fork (leaf 0x1e61d439863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1722c454889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1f63cc6d8d3)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x13623c45883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xbe16c0f81b)) (.fork (leaf 0x16a2cc52835) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e23bc738af)) (.fork (leaf 0x17e2844f88f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xced96242)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 4 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 8 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da374668cb)) (.fork (leaf 0xf21a433829) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1c22844e899) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f637c6d85b)) (.fork (leaf 0x14224447889) (leaf 0x10c611266))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023c440871)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21dc39837) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x5)) (.fork (leaf 0x1de2fc5788f) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1b62744d88b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xbbd702de)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x10a16f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13e2644b893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1de39c678c7)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ee35c69897)) (.fork (leaf 0x19224444809) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xba1540e815)) (.fork (leaf 0x1e62dc59893) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d239c54869)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x10915f) (leaf 0xcad8e240)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 7 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfa1b42682d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc214426849) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3703e0600b91682a04c038) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021fc3785f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc48831) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ba2744d81d) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xc357f2fc)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c234467851)) (.fork (leaf 0x1e61cc29833) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17e2c4578ab) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1722644b889) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb2d5e2ba)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1c23646b859)) (.fork (leaf 0x19a2744688b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xde1ac1782b)) (.fork (leaf 0x16a2944a835) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1de33c5786f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xd259d338)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 92 [90, 96, 84, 76, 124, 28] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 5 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 0 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 9 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ce1bc33827) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f63dc79873)) (.fork (leaf 0x1822844f891) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f63746d85b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ea1d439835) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x2023f460881)) (.fork (leaf 0x17e2bc5388f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xb8d6a236)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be33c6584f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fa3746689d)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ba354668c5)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ee3646b897)) (.fork (leaf 0x18624c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762dc59893) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c72869)) (.fork (leaf 0x1ba2744a81d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x120810)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1b43584d) (leaf 0x12681c))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c62cc51883) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16625449883) (leaf 0x110619268))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822e45a8a9) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ea3646a895)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2102202402803004)) (.fork (leaf 0x1622bc54831) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de39c71867)) (.fork (leaf 0x17a2744d895) (leaf 0x12be50278))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11e80c)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1c2344678c9)) (.fork (leaf 0x1e61dc39863) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762bc558a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x116a2b)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb0d5a2b2)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1b235c6a899)) (.fork (leaf 0x1962ac45883) (leaf 0x131832))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7a0d416825)) (.fork (leaf 0x1722d452835) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1de39c678af)) (.fork (leaf 0x1be27c4b81f) (leaf 0x140850))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xd0d9a244)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 0 2 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 9 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a23346288d)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e638c69873)) (.fork (leaf 0x14227448821) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x16224446889) (leaf 0x10d613424))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ee1dc39867) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x4e01c)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b627c4d893) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbdd742e6)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d22a453889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1b235c6a8d3)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x11e23445883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x109145) (leaf 0x13e25c0f817)) (.fork (leaf 0x10f1b3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da3946686d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x121892)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1a233c6584f)) (.fork (leaf 0xe21bc3582f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1161a5) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16a2744a893) (leaf 0x13583a))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1de39c578a7)) (.fork (leaf 0x17e2f45d83b) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x2022043f879) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x14620c11803)) (.fork (leaf 0x16e2d459893) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x11f80e)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12a824))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023f4768bd)) (.fork (leaf 0x1622bc5382f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ce39471863)) (.fork (leaf 0x1b22644a889) (leaf 0x139842))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb4d62234)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1f23646b859)) (.fork (leaf 0x13e2444788b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023c4748d1)) (.fork (leaf 0x14227c4e899) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xd45a1246)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 10 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b63346588b)) (.fork (leaf 0xde19c23827) (leaf 0x124818))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1c22844f899) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f63746d8cb)) (.fork (leaf 0x15e27c4788b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1d439835) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023fc70881)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1da394718c5)) (.fork (leaf 0x13e2744d88b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xb7d68236)) (leaf 0x1161bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x19e32c6384f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x17e2ec5b8b3)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1be3646b897)) (.fork (leaf 0x18622c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e62d459893) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239c728c9)) (.fork (leaf 0x13a2544681d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xc7d8830e)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 2 2 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1a23344684d)) (.fork (leaf 0xe21b43584d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16629c51883) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c23746d8cd)) (.fork (leaf 0x12e25449883) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ea3545a895)) (.fork (leaf 0x1f22e45b899) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b235462895)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x7506a)) (.fork (leaf 0x1822c4578a9) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239c53867)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13c848))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xc0d7a2f2)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61d439853) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1d22e454889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1ae27c4b817) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1ea3cc728e3)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19623c45883) (leaf 0x103e00260))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1422741081d)) (.fork (leaf 0x17a2e45a895) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13e25c4781f) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x122814)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 4 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1da3346584d)) (.fork (leaf 0xde1ac3182b) (leaf 0x12589a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f63cc69873)) (.fork (leaf 0x1822844e891) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b634c6585b)) (.fork (leaf 0x1a224447889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023f44087d)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1dc39837) (leaf 0x12c828))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x7)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ea394628a5)) (.fork (leaf 0x1762744d81b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xbcd722e2)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021c437851) (leaf 0x128820))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622a453889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae2644b893) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1a233c668cb)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x19226444809) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xea1541a815)) (.fork (leaf 0x1e62ec59893) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13f84e))) (.fork (.fork (leaf 0x10c15f) (leaf 0xcbd9031e)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(prev h 7 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de344678cb)) (.fork (leaf 0xe21bc35867) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba36c6685d)) (.fork (leaf 0x16a2644a893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x11620c05803)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17a2844e895) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xc4581300)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e234467851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x110a1f)) (.fork (leaf 0x1622bc5388f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1422644a889) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x11a804)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2744888d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x720dc1a833)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023c4768d1)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x123816)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 5 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba334658c5)) (.fork (leaf 0xe21a433829) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14227c48821) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be36c6985b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x133836))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xde1ac33863)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1d42a835) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023e460881)) (.fork (leaf 0x15e29c4782f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1b62744d893) (leaf 0x125643274))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb9d6c236)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x19e32c4784f)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x10f195) (leaf 0x13683c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ea3946a8c5)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ee35c698c7)) (.fork (leaf 0x13224444809) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762dc59833) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xc9d8c240)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 7 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xda1ac2682d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16625c49883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe214427811) (leaf 0x14227c4e89b)) (.fork (leaf 0x1722d454839) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021fc3b85f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2402803004003004)) (.fork (leaf 0x1822c457831) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee39c71867)) (.fork (leaf 0x13a26c4681d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc2d7e23c)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61cc31853) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1762bc5582b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023846c8a1)) (.fork (leaf 0x13225c4a889) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb1d5c2b6)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1c23646b8c9)) (.fork (leaf 0x13a2444688b) (leaf 0x105603262))) (.fork (.fork (leaf 0xb214424809) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2d452895) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1de39c5786f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xd1d9c244)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 5 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 0 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 9 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba3446688d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e634c59873)) (.fork (leaf 0x1c22844e821) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x16228448889) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e635c69853)) (.fork (leaf 0xfe1dc33837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x5b036)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b627c4d88b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11d88a)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1722a452889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x16e27c4b893) (leaf 0x13783e))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ea3cc6a8d3)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x15623445883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xba16c0e81b)) (.fork (leaf 0x17a2d4598a5) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1181ed)) (.fork (leaf 0x14227c4d897) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xcdd94242)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 4 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 8 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a233c6388f)) (.fork (leaf 0xde1ac3384f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1c23746689d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x17e2ec578ab)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x2022043f841) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x12222408809)) (.fork (leaf 0x1762d4598a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xc658523e)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1622bc4782f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b22844c889) (leaf 0x12163b272))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb5d64234)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c23646a899)) (.fork (leaf 0x19e2444788b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2cc53837) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1822844f89d) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xd55a3246)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 10 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2da44dd452394a6148a28ac515153d15362c285328a97253449a83908a93139c46b4545891207a423c452d8d7e18b2295c48908f1144e52e8512827f294c26284cf027e08da294c9f30831149e42e8b2110b5148e3f288d68a432a844168b571055147e47c8ab48a3b3c2415e8f0a8a3719444da44fb89f62a7228cca9d0a1a13aa28bc6d70daa08ba28aca550a27194438344e7913a139a288c76d16921dca27dc5ed165e17ba275ca9d0f2616242f644e98b1e174a26ec93509b9139e44d822e89c3218c4328ab489bf1f7c42944dd929a0d0c1c844db840608da26cc85516ae214a26bc4bd0671135654f86cd14aa1c1a269c8a1045d02260448569153d134654d89350b2a174a267c8d7037a2372266ca9f14ae1c1a265c64f045d13263268698898f1f8c46b44c591be2d5446e44c38f521cb439584ba8983215c5a9885a897f2aa45148b63144912f64c08983045d12ee4338861046d12e61a3834311ae12d65298aa88967175c54d44b187ce12b624c8474895312745318a9e894b239c25244a7869a0d3c11544a591d608da250c5db1535126e32689830c5911ce3518b3b0d3911b64408885045d119e54f823f15de08ea232c08708c3295c54f445f865a11761a28341045511661a583490455115e18d8321046511567958f3a88a30bc46c3444385e2361220ac2f11b05102e1788d8085af0b5c651440985ae3282201c2d7193d0fe616b8c9c87ef0b5c64d42d985b232521fac2d919250f9616c8c9087c70b6464743e185b2323216ec2dd18f10f7616e8c7687b30b7463a43d785ba31ca1d8c2dd18e10e2e1888c10870f0c446074385862230321c1c31118150d7e1768bee85e70bcc5ef435585e62f7217ac2f517a10ca617a8bce85b72f0419482db17650cee1948bae8673294c3f289b48663294c510432d87460e4218bc60b0c1a2ad2183c7c9138e1ff2178cd7b04d235f201fcaa105ee00fc17f42ef97ce2fa403f42dd98da099c63742d99912194c64542d7992e0a5c64c42d5988203a462140f981f2314c6208c43058e03e4186831118a60b146008c11184603e462a8c3918550b1e60a8ae5182d0b166218c4117ee2b6c5fc40f9865a034e069831118260c34602830717ea0bcc5f280f905aa0b5c16c82dd058e0b1479c8f3716e90b161628b82858f0b1c5c842dd85de2e6a16cc2dd17510b5e16c8bb885ab0b545e440f985e22f5a069c311061a0bb417982f5184e30a460a8c17182230046018bf717f22fc45ef8bd101f20b6c16b8bb117662eb45d080d3173d03e65e08bbb177a03e418b432d987a30aa194c329173a09045cf432985ae2e8218bc5e515390c46603828b18110c36176830717e50bb6186831105da0b6c16b8bc3178a2ef45d88bb3175a2e840688b9e86230bd45e9430d85e62f82183c30705ea0bc45ea430785e62f8a17acbcb04f62f32179cbd904a22f6a178c2d505da2f1a16ac2d905aa2eda16cc2dd05b22e9a16ec2ef05ba2e62177c2ef05e23cdc79a8b7285e30b145c042ef858e2e3a176c2d505b62ed216ac2d905aa2e9216cc2dd05b22e5a16ec2dd05da3cd47998b7085db0b145bf42dd858e2e3216dc2d505ae2e8a16ac2d905aa2e5216cc2d905b63ccc7988b6e85b70b145be42d9858e2e2a16bc2d517260b5c16c8f2f1e5a2daa16cc2c516f10b5e1638b8685ab0b5416b8f311e5e2db216bc2c516f50b565c482c7952e2e12162ca9316ed0b060048b1900150afe0048b1700150af60048b1500150aee0048b1300150ae60048b0d00150ade0048b0300150a6e0028ac5000d0a5e0028ac3000d0a2e0028ac1000d09ee0028abf000d09a60008abd0005099e0008abb000509460008ab9000509060008ab7000508de54c8a95156108ce54b8a93155d08be54a8a99155908ae5498a971555089e0058a8f001108860058a8d0011087e0058a890011083e53c800a841327e4005420793ee002a102c9710015080e3fd800684031fe400341f98fee001a0f0c7f5000d077e3f9800683a31fc400341bf8fde001a0dec7ed000d06d63f5800683671fa400341b18f6a000a0cec7b30005066e3d68002832f1e8c00541938cce001a0c8c665000d063e3318006831b1974003416d8cb6001a0b4c659000d058e32b800682c31954003415f8c52000a0aac581000d05462bf8006829f15f4003413f8af6001a09ec577000d04ee2ba8006826715cc003412f8ae2001a090c523000d04362908006820b147c00340ff8a3a001a07ec519000d03de28b800681e7145400340eb8a26001a073c511000d0356270800281a7137400140d189b6000a067c00709b20012066c00709ae0012065c00709aa0012064c00709a60012053c00709a2001204cc007099e001204ac003099a0002049c00309960002048c00309920002047c003098e0002046c003098a0002045c00309860002040c4b3001101f6256800880f7115c004406b87ba0022032c3d90011018e176800480c30b1c000405f8132001202ec0950009016e049800480ab023c0024051811a0012027c08b0009013602f800080970174000403f80aa0012012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005004e000801300050046000801100050036000800d0005) (q (ReplayFast.packedGroup 6 0x32b21ebc8f907f20f8c1eb8c8091f30604655477787061d1c177835506520cec3c446d992f62a92362ced913da3b6a261c97f0c661b143164335848e0cd215bc2b70eee130a24ec49d0db11ee612880870ccd050e133818302ae050a388c26910121f843dc46e78f261fa2340c2510e211866122814b0d0219fa308c6e7155115a64e189c50c321842160c2c10ad10c1e14d83068937099c24d44b189622aa225bc44505820f1c25b45d59536175459284a08227069c57581a8821f043c089409b8516026a23dc47b155111d623a8aa891ef11f4554470f8e1e2a7a467c70d153d1c263848a9e918709a43dc48b9933a2a9215ec2bd14d51ff614d87fc916f0afc25545d38ba62a6a45ac5d51535160e1458582859309a4164452584f61492459c2b912e520d641a8aa0906720cc55048b184ce050a334c2970cd122be1288066915b0bdc55048ab8482009a0b7c29702dd10862108aa6883f107c553441d883a2a9a316c2670c5908e611c8a9e847708ec54f42c3856e0b0a11ec23d153d0bfe17f8aa085fb0bf455048a785f22a82211c423154d22964cf8aa491232684552482b90562a82447c9a3154920b64168aa0910f0afc53e483190622a8243eca25155121ee5148aa890b70b04540484f94422aa2425c9991549210e5158aa89083289c554483f94462aa223bc477155120f62f98a9c8ff7094429945f78bee2a722f6c5ed153917d62fa8a9c8be317c454e479f87b22a6c3cf8c611856315c62c8c630c06310c6238c3105ea30542cb8c168f3f1fec3cf8c43188230ac61882c705e920e60f18837854e09d2417ce3d0c6e38fa411c76b167e1dba40ec0b9016a08aa40dca9b0ef6151c2594813858212da276c2411006142c27647898f122efa3cfc79f1895122e2458efe901b122c77e47fb8f3e3132177c2ef17d51d1e3a38bfa8ff320bc55047f79bd60c8c6f6473584a20d1439a471d9a4a1c7469347f59c7a23b471f47f38d66076c11b829b04651fc66b087971abd1fbe6998d351a4a349c68c8aff1a211fb66f588691bd91c1e3838a9e85f70bec55047eb8f261da23f4c5a10ed11f46253847e8e5b12ec39682368f9f02ec13a47c791d2239455a44ad895a2aa23dbca9f048608f23dac39d07860e623d9ca9f0aca13322d4c5650bd915c62b88aa8870b194434c42d5848213b207cc7af0f620b5c16c87a7190e0b743d9838501f20bb4186831118d2315c6358c151856039460b8c5917d216a454d40e597de300c16a8c17182a316462b8bf717f203942ef8a9c85ab30445ff8c0f184a30e416a8c4e870b0d7c60f83848f6730ac1c38c3918a203e463547b1830232c23d7ccb319811eb60c08cae8f4f0f743d3879f0f533144179838718751e9e633879f0f47312c6208c4318ca31645748c568f3f0bcc1c2cc3518550bd616d8c1a85e70b6c1af8c2085b70e143cf87a305e60bd43c482da8f470bbc5f6479f8e8e2ff23c4cbbb0a1e2ef23c3cd6d056e35ba3c2cda7053636a21e7c785153a39b41e78e6e8f0b39b44b38e6e886b10d45528ed113b63b3a21acaa11d9e10d4768448b954a3bec2458ef88f073c6c15f8f1c87173c8c1608f24870f0d7c612838b0e8e0c34600435f870e1e0c177835e8f071d1c5ff4181994a329c0c08aa68ea336643f38d9a846b08d454f474b953e19443c6870e84cb34941328d268e8f2fdc0448bf88e8b315c62c861b0c2a08da3a1cde51bf237ec39fcdeb1bda377c5838dd68e6f2a7c328878d09a91cd603880668e6708dc14582328e5b1f1c41a472b90d621c411b4711912214f42994705824208da381caa5133e2d3c4d041638d32058c34e4701867e0cdc11946ff954200d419f82f8847f08fc54f46fd89162a9223cc47915511bc654e85a10ddf1e4c2f6416182c2063434d448b946e122c55446ed953a17c433086eb8bfa08da19acaa104860914124823306660cd455946e983ca079c11546e7946625d451546db95660a8c121823a8db31f94470441b954e10bc0bc841a8bb3176454d468195ae086233fc2450296086a33ac48d0492085a19acaa1084e0cd417f466783ce019a332c3f307e208aa331c429085a2aca330ca9d0be204bc2f6465d88ae0be232dc27516021dd232cc99b1549136e47084db11ad195e12382328c33185c30c8ab48c2327244e289c3138e08dc30886131569195675989cb1d6918f620d8aa689a7228c269463b900a08ba31cc573137d18de47e88f7046d18be3938ab48c5727344e78ab48c53336c67846239a4a092c69345c58c9e1712310cb1f0bed18364708b2b11b5044e0898a9c8c172a9c1f385e9887e10622f3c7e513d613622f2caa707ce176e22084188baf238459688de8ba32a7c3cd855f0da614522e2ca55097a170e4dc8b531379106620c8aa68b7f294c25e89b88b773b8c15d8ee489b704ec26d45b79d663ad44e889d3046d15263f28a530a9116d654e82af022916b64ad84c4821f2a7456c810e8b5728945a48a2a8acf0e4c584838e811302242b38a9c8b0b383c71245819cf20ae473d45799e0a15e22bfc7cd154915f6585847a8af71c4454f451d8a3a3c3a2bcc51d1e1915de4e289c3156915d61e18ab28ae7293c5248ab48ae311f457c84748ad715ac2f9456d95420784100882a8ad72c742fa456994e2293c3cc8a808aa31f3c552454f936e) (ReplayFast.packedGroup 6 0x1e9c07c4b8f9d0a1b647434b8d98f6053463e4b0b961616ec54d84f908a92c2e5508455007616ea572cae516162a825c5ce631cc22e261dd8a9a970f3c641c547d782fa10fc21247bb8f761f5c4614b7396e626f25c2c7c10cb12a8e5518a9e94c7295c53188f6970720f407585ec970301fc2a3836e96472a6c2fe84f7151a2c8c45a4b7f8bfe180455a4a8d951a2a6a5beca9d046e140c3764b7b953a17ec2ac883c96f3110421249db8fca27024a6c9db15490b8e17182c8877725341dd8aa096ef00bc4554b75953a159427d4b73837e26d25b8caa1097608dc3e4883496df25d443e4b6d893211fa562c8d7158a238409d823696d7159446b4b6998560f5a5afcdcb1bbd073e66a81cf19ad2c265848a9e96bb129430684c50fba156c11b4b538ac208ba5a7c647137a06443504b4b8e5208da079c3850ca203ca597ccd50d66335a594ccfb1a052c9e54f86450d42063c2bd4b25953e1914387818f0d412c760998236963334943948d26962f233c0b487068f7f1efc4614b1590ae2d4442c4b139c2a3872586ccd50d56335a585cd890aa2362a584c55d11ba05544674b0391c204ec46b40f381e61a8238dc7150e352c062868a9c95fb1f3431a89c91095299e54f871714cd2bce316822e95df1f64471471b8e362ad2576ce351c912ba61e48a9c95cb36241698d8a95b710fc21142e585ca0b22562c7d911c207e442e4ac3897608dc560c7d910b92afe74d8abd9d563aea55dc37d04652ae64a9892d0a3a20344b5857912dd2ade38c82369563340c68c4a0d941a2a9a557c7f9169620c2556c53f0ff529ee553844114f52aae28685e695471c642ae88ce95332a744b08a9d0aca2a5e28685ec952b2a6c55084f70ff229dc0868b230bb12a4e29d87fa89e313c416a4a91953e191438b870e8327064c0b6870e951f17dc59585f0951b13dc2fe85d895172a742fd855b10792a2655481f11503122423b4a7d8ac21fea53dcaa7030a106253cca9f0ca2159452e870694ef043407f88b494d721dc4398ab494772a945128a3a847708e4576823a94cf1924387472393da10722edc1770bb51c7e25d87230e3d299627982d494c319b4335822e94a319bc31e4a4f82f208aa3e9c7bd0fa6230a3ccc78b0f3215da524c6610be204345124a45854a09d2520caa5148e1f3445c4a3f846e12ec3ed885c94772a9444788910f9228de31a8236945722440f08658945325dc4bc822e944f1f04461472d8e5a2a8250cc977143128964e389c9046d288e0e58035022528663e18710941b18f4579842294070b3c16449ff955212240fb847893fb122403883688a8b151455443ed87de0fb411549fb92ea2a924fcc5990ff527de4be897f045d1c7e270871f097527d64be89f38fbe230a49bc3bb126e2a824f7c66d0b4a1da24efce191c65277670c8e2c93ab37c470349d39b8e376a4a3cdc71bc125164a2894693a334ac69f493d9a563512399c7331a2924ee67f8d14927333fc68d43f787ee33c20c0c181199924c665b8ccc8fe706046634783996e331a3bbc777128235023bbc777127a34b23bbc7331276345a399c73312723402399c3f7126233ca36dcaf9090e2a7c24186da87ef0f841fb8cdc87c306041f08cc88303122c0c08cb8804f0904023802687a3258c1e8433f867e21bc43c83370e65171635581d30fe514b6335897904ce1934319852c8a9b227429d82510d8e15842a643d5812202342e243d387aa0f4a1ebc2db188e0f5c3c18c5e89170b6c1d88777189110d621a848a92a7254c24549cf9d623afa4e6ceaf1d7d26c67478ea0935b3a3c74f49ab9cba24a24d4ce3b1c9d269e71c8e4e934b38ec72649a39c7239324d0ce0f1c4d267e6f38dfc933b37a46fe499b9bd237fa4ccc9011ba511466a584509317353422849879a4634da4c2cd211a6d25ee6918d3892e733e468540f981f233a24b8c0f919cd0b6e4b882db183925c660c8c3287173c4c1c5496f9e220e2a4b6cf131e2d25ae7888f168f3f1e7c66847a78f3e333a07cc79f01f2334a1fcc3f919751e7e4b587ad08120fd43cf87a7190925ae1fc8cbe92cf0fe465e438b9e2a0e2a28ecf070a39122e77a848a901b3bc440644359d9a10d24a9cecb086924b6763892c925339ac49449259cd224924a4ce6712920f3c73949498b0239fa480cd97120123fe6ca88fe91fb364c47e49479b1e23e2228cd5d08a1110e6ad8442882b356420a49459aaa102a4a0cd29127b344c49dccfd127333bc498ccd907ef33141f0c18119690ec662e83d683031e0c0c083f707c231fc62d83b0830306046544783988a1dde60c8c2e8b772eb43bb445597561dda1c5c45507161e0c790438b87163ca222ac4550b761e0c78f45bb87163c9a21ac5bb1dc210d476b45bb8b763baa496c92d1dbe10d476a492d8b763ba2494c929079e39da494c5811d05249649283cf1ce924962c08e809203240449287511b4924963c28db2920336d46df48ff91fe24043a88da292031e146d848ff9b6a36f247ec8fd11fe1d446d048ff8f0a36ba47ecdb51b7523e647c88fd0ea2367a47ec7851b5923e66da8db888a3114447c87f11ad523e63c38d788887110c47c87f11ad123e63c38d76882b105447c87f11acd23e63c38d748817102c47c87f11ac923e63c38d7287f30f8c201879f07cb320c1f243e38302))) (q (q (ReplayFast.packedGroup 6 0x353e3bd88229a9b37ac3808dec9a9710546978d428617143c1858852882b2f0420a494597822512221cbc10885262e5e0898a88a32f042284d45945e2dfa6a0c58b126a248a69fc0b9008a22aa69cc0bb0b2e2a62261c64b0985328613e8ca09a6f2aa453a8895109d34d62c4877b0ee92ca669987ef0e3a2ca2696c6fd146a084a695c507198134a62548499136d348e553842f1a4305f431e4b27953e2c9c5968b249a3714343c981629a2f37ac43c8dec9a2b188c6974d13954e10bc5284a9995321e6c54e4d0b890e22da680c80b0a16214a218c431129a2a8267fc9b516ca26da67ec50510f22152679c79b0ca21c4a678ca3317c92b6e5538adb15e2182a677c64d09ad337614d8236993b129464e855d0989336e10c8215052601fc2e94cd98ac217b2666ca750a2e2f925fbca7517ed0926124824315653326327862c998f2aa444f884e978335441498d4e8f3f2f043cf8cc595ea332a3cfc79f19c52bd666a8cd715ea330a660c59114c932e64fb8af2907309f405d817d107132de4f68418977707941f58bba996b27b421f89bc89e3201c2784cb1955211645404adb87ce2b6a657caa511722d344484cad8b3216741174cab8a7a1fea5adc8d716b62362654c96312ae0e62614c2330cae01dc027cc2900b6013c04d4ca79966320c66f8ce1039e330c3c14ca58792159a651c50d192932860f18a44993f226c26348f1913e0cb228fc8f10a3d327625282370fba238264dc3a9156532661d18398992f01fc2ec4c958f360e12649c3e907d6317257fca9d12c22dd256bc219130f2b5c10d437186de2b5c1b8497b930e25ec6928d271a3a344457f8d0e992322d409e85d2949307c413a4799953a1e64524465b8cb61daa5e2cbc5136123f65e289ac882b105447e4bc18f3e33924d8cbc1136124065e08e9c91ff23fc57289011ba9323e47f8dd0991b23fc6e74bc79cb62f1a62ec0bd18b9316e0538c5a97af024c5eb41f3955207cc0ed4ba197422a92638c94318e12ae63c98ab88e63029c3984bb78ffe2eda5cfcb9f154d17fe2c4878b0bfe17c22edc5db154d322e44d89f48b37225c2cd4ad991422b62557caaf154128664448a1899131bf450284789907259c4984b4196822a7a640c6530ca208fc1538a9e98ff294c4214c7d94ae210263dc3e907d608aa63cc78d14c21dd263bc2c9045531d6554866508ed31c62a38c7098e713dc4194c718f9a291c45d4b6f9552220c5298b6e98df294c25f4c6d94ea248a171c3e905c5319672c8bc698b7316c5524c5f886622da62ec0bf0455316e51286351171313e4e387dd137131265b9823696db07ec5b640b787920e6a059c0b3016e08aa2cbc59715352e2e5c589ac988b370c6e54bcf979a2f3c028c6290f4d013e0278051042d30be7228b0b97863954585423b84762a7a02dc05b00be085a614c05500ba085a613c6cb0d9208ba1c0ce3d070238fa091cc5918ae048c54d8ba5153930963f68aa0960f37ac5838dec8c77201c31d4ac192ae2b02610ca9d12ba17b260ec76916621dc230ac61515351aee35d85631525163e2c7853b0d76302260dca9f1a1e1c74609cd191a5d2afe4968bc1157d195e1228656981b0d0c244847e8d3f191c4f5869b167e1a7a289c513153d302e4498897045d302644b8c078ac61fea602c50509b51fbe69a87ef1a1e34625f1ca25137915ae2b58a9c8c23294c308472f9a4a1cbc6934b0595420bec58288a683b312f45f141d583aa07645594bfd9c923aec72c8eab178e221e5e08e9a8efb1df44ec888697f72c141b6455192ae235a169c2d30aa22a8259dc9bf167626e25fcc77b0a8e174a5fbc6cd14aa28b232ec65d15412fd63f188c297e728d45164bf192ae179a56cc97d17d908f654f823d15b208e25f6c805144d2fae4f58338970b2a9411789f717092f964ba8be394a628b25f0c97514a6139c5164bdf9bae37d46fb87ed1b86274a2cdc59b14f9076e52a884e83a7335466b81d303b608ca375c5fb0dd52f7655082d105fd2f6e28685f093ff2aa45ed83f313fe19925edcaa9091211ec47b81f508b127fe22c89fe97b302ec54d85970ee52f5e4fb8a2697ab165453a8822957316243b946c58d8a2ae25c5cb8b13552c2e5c5894892cf2e344b3494595ca251247ecae511f923fe57288fe93332b944cc43f9971a0fe20c0cb0b171a06023cfcb8d0f3d2f4e5c68b0b0e651fce5858b8d0fe52f465c68b0b0eed2f3e5c68b0b07ed2f365c68b0b07c12f2e5c68b0b09152da65c68b0b16d12f2607c897292a71b144a944358d8a10d2496c6c5125926c65c789b0935b2e3c4d64bc7971624925e2cb8b1253397c4944bc3971e3a2a5e0cb8f1d192efe2c68591045d2ef64a588868567127c21e83cd0566204a5ddc15b11612ee63118d328e632a7406485010dd91cbe398872f046d2ede3f087be96df28cc5b74bb5954e11240c38418976714344f58852976334941318d26975f2aa43668a57109d2ea62ae88da974f2a7c52a86510e1d2e9662c860318ad2e8e51289750b852e864ba8a2511212e7e217817d173b18f4587841c97370c7418f8ab29733202c5cbc95712452e56553842f02ee107a5c3c51d101a15e45c34b418e122d043834b938b861f942bb89e713692e463ff8803045d25c64b189570acd03e65c6897101f21e9e0e78cc281f3) (ReplayFast.packedGroup 6 0x2a744b0850d1ace346c75fc66109753ae64958b969d6f2a7c36585630f1a144a75ac5010be13ace54d894317f213cc6ac4eb1903a329216fc2df05911ee603887b89d5313fc58a4ca182e632826d4c1751b5135f66be8a9a9d4b1e043bc8576957b2e2c7248abc9bef2a7c52e878d1bed3a863c686b70ee9389e52c8e2687670edc1d94617953612943e387790c2e22d21d9c48906c20ecc74fc24915d52ab62ab8aac8e371c6c3e54d7d9afa0bea706cd2f12790eb655083ad115a00bc2538e0c86670ccc32b4e9d9c5238c258fcb1f15411f2e2528a250f9608da74dc51719e13a560fd8dbb046e0a6c7454b2b953a03245954e8f86860cb24a7c959129e1e043bc857715492fe65fc8a9a9d1b28944df4b7b953a159452e8b7b107a2e0c5128b55137e19243ee86ea963f0d0c1d18b1e9d1718642448c288bef2a7437585f70dd93a1e4d18e3517163924742cc651d073a8c5528e910caa13f23cec79d12c93a066dd8c71894a31c273fc62912712f4e5e989d18c46274273dc343193139e628386989cef15842b547cb8fba1f2c3fe4e75953e29742b2879b1bef19445a04ca7994e33d26edcdf71bb539ce2c483d09cdf1e3460e4e6d880e08d2093cc59024e315a095c1d31cbd04a6094812a9cbf397c4a2486f8fb621ba735cc2b153632cc54e8c41174a0782734c9c70fb626fa733c731046d28de18182fc8e0728dc3814d159a2a2a7a13cc27904e9397e62489d09cbb37ac6f68d170e35393e3f08bb281fb03f42e94bdf9bb62c1c5ef4e4d9bbe368a5a1cb431a29351e6a384429c831adc3bd876e9c770ea45574e398f1a309c60e4cdf99be33d2719c31b17b937d62e28cd69b4737d46ed4d43862e2892199c3330491114e4a18452970f37e44d18dd5171638844e68e35170d2bae10a8aeb042d3126314893a983737d46ed8e1c97fb28944dd4bd199aa335c0e9828b0d652d0e6828b42970f2ff43624b439a1e306c68c8da2882b350c20a4321954200d419082fa957b31944e688871d563aec4968b86825704ac55942fd85fa2a82557c2911a150e261c488ac85fb0bfc56682fc94cb2f444a247cf969e312227ec9cd110e2af436244f184fa07c43e7445389762aba227c4f70ff10f4e27e84f087a31e4c3f58b430ed90206040807b060a01ac22783d107a6114a4eac9d313a921be4378a649c5b136c4df4e278f2a216a0f9c1f103c607cc54f4a6b9bd629ac6f64e258fb621bc42a4e198fba1832709cd591a9d38464758ba899571b2c6554e038776258c4b08ca91c062a7405c84a681fb03f42594e0f810e31da706c3bb125e0e42705c92f0ba532ae2b18caa8f9f0aac3e74e07852609f43b94dc78b1216546e34e03877624bc1c949f38f8627ca678c88319e12c76592874b16e62c743834e01996607824b2c96510b537fe5bd8b7c9bfb03245be4df1814e032c6d64ba1954a029c06586351741360e55287cb1b0537a63e187e111851ace35586b3046d2eee0a48bba9bcf2a743c98da49bc334941318d2696571bac39885010bef2cac2fb4dad944a26fc2e187db0c9208da6cfc653011208fa6cac1491161343607581050d392a06554834315012abe55784f70e592f3e6768dad09652c7e6ca83988b27164c27985d294cb216458f885c90db13dc11b480d8a12299238dc86f046d1bee38c87170e3621b411b46f98df61be44da4579901a15e25cdc4451735078667581e1179d1b166cf86c493ab366c4ea49a19b3626822c2cd9b0b0906060f0818097a707846758bd28fe707843f94bd183c233ac5e84bcd83c22f325b4c1e116d118a66758628979333ac5e440f999d603e467cccf91a1914766cf851c8af3367c2bc4ddb9b36382a67bcceb19ed33d66758cf49bab366c7064d7d9baa2a846be82fe9bab250c27c85d29b5f151c3bd8daf01fa174a6d7caa10ef6206c6d785d48c43188441e46bb977e1aea424c505108a21246e9c4a50bad37463f289be9b9f2aa447b8afb08ed371e54e83c9071d36fe1c88ae3073135f61dd8d7c9b7b0f2405d838e9b77191c4e48b549b73009c2534db383d607ec4114db1805e22b255bc717156d36be01d8dad877622b2013c02f0172009a6d4c02f1a7d369e40e838e9b4b2a742c4896115162df25c3cd9f086a2e1a6d1cd3119f624ea12dc25b156524f649e84149b432c1c6eb4d9f9e02297c7814d9b9c020d1c7014d9994c21e4c3ba4ced89662c6c2504ae98b2e1624574856684c7098c12f823299d733ac0f58cec97732a9c2178a0c8d9f2a7c6888d1d177107ae36781eb153d365e36c8a509b2b0c1417f4d93806a0c845824d8f806a19726c5cd6d105536264438eaa9b0f2024405822e9b0b00ec4564d83954a271c4474a4f82fe293a6c0c9d1128935f601d85d2840306d41008b3a9af733ec3118d03182535e60de8203167535de3ee8b3b040618326bac431083935ce1178c0b118535be1a8838e9adb24d41dd83989ad7078454e8c41174a2f326b4c657047d2f2e0f08bcb1535078660a8597182d06ce0d981e11675359e286896110bd35966468de29ac31f7459d8d5f819a03246aeca251549356e3ca89e910b5356635f86c1045d35566aa8aa697972f2c5b48ba5188535560be8811885e1072407c80f1022174a5aac9bb16aa26f26a8c17f02f2129a53cca9f0f3629e264dc39f1935)) (q (ReplayFast.packedGroup 6 0x3b8422943898f1a13dc0798a511a2610c44164337944a08dc0c68cae8643150c47588ba861705e45dd42fd97163a1217dc58519ea3a1a040ca61045e142c3c68384807f2a9c54d82fb01022c3c01f830b13da1b646dd8aa107463b3c17e8a9d10de379a185caa1085e2c7a040caa105f62a9c54d842f13da18f45dc8d5101022a842038a9f0bad02061d18ecf05fa02041cc42fb95362a9c550842f0b2a24bc19b8aa70866105c01f8aa1085e27b44ab87e5064200bc17d8389061622aa190c433154e1994128803f153616544978957124629d458787e50db227b43e78a9b125e16544ab892314ea1edc19047cf90a6217407b87cf153e36ec252849d13fd1f3e52e8df119391ede4f684491b762a6c4978595153e29743c68651196a33fc3f18a6101e60e1458e8c9d0f9e309c4a7854301a2174a219c433154e2a84217863d02fe106c54d803f13da1edc0f487d182be2a7a3dbc92f0b2a255c4918a75196110ce01f8a9b0b2a24bc5538aa1083610bc31e817f094e1a045538aa1085e18f401f8a9b083605fc11581f71aa224bc2ca8edb08651a0616484010ae210ce4ab8c6c87db1bf45198476875b02f405f86651a4507065298dd081ab25ac4b7403f954e035401f81c1161e0fcc1f886d9154210bc4f687e5153636ec58f83ed07760eb470182fd103a33f438d80cd1bcd0fb655083370767165c7474337874636145fc40d5953624bc2ca803f0ef6151c55381c1161e1b64550842f13da2fe46d78d7d01aa20246ac85950a5a36ec6c38aad0e3507065538aa11a4600fc0e086c3085e294419b8aa11a4600fc0e0833515350cde54d877b15722a7476743358d861dec5ea41c38d6e1e343b941c183822a9c550842f0c7a05fc20d843283832a9c5508a9f085e18f40bf89ed02be35441f68eda81673174650403f807e1a0436c87b715422a9c3408417085e27b4761803f0fa22a7c6888c9b1bd6288c223843b19661b641f883f3016634ec6eb87e50fea070c0dd8dbb0382044c6e9802f1906199454d8c2b04a20cd472884a71b0e151432684a919fd0cd654f81e91b8632cc1fc879f19f6341c6888d1d0c4634cc6a38c8d01f225ec4cc8de313362a8421783371ad6021c1d9823f05fa2abc19a4deb9b8632cc1fc879f19f6341c68e86231a661b641f883f3016634ec6a38c8d01f225ec4cc8dd71bc6266c0f487e50fea2a846618dbb1996374c3c183371ca224441d18ec705fa12a467e8e2c9ba72f2c61543378c463bbc7488cfb19c235ec20a8dcb0e86377c4d08e2913462e2c7418c651c9238d46a48da31bb637ac6f68e5d13a60cdc145812a816707a413e80b3153a25843f2850d10aa2a743c98dbb12c209f40f48aa1085e186454d833f1bce162454582fb019200d474a4c9b8fa22a7c5538320816702cc41b47d1807e27b40af432183d22a842178321088a10e41d987d105fa22b45578289173600bc24989fe8fa307a45508e8b06360ecc5ee4681807e1a044ba87b7954227b45298dbb1cd21b6c54d8de71d9d1b6e53a880b10123a6a0cac1951d151a065538aa1085e18f40bf841b007e27b40af8a9f086707a4658415f8ca2119a01fcaa708662a9c404880b154210bc587863d02fe110420d8a51173e27b40af8a9f093207a436d8a751466145c3738a9d1536165460e803f1aa21e5c51689f704a21a0411580891cda0b2236dcaa1154e2e7c4f68b0f088210bc528841b0c7a05fc0af8a9f03d23b2a219cb0f08662a8454d85d79c423b3a219ca9f080f12641cfc1e918190cce54e8d1b1bcd00fe54f81e909322a842178b0f0c7a05fc20d8a51173e10f421b8c1d086635443e88797090600fc64d839f0f6e1b6c2038e0e82bf374c54d878d1012202c6138b590b2a38e4132877314e629bc11783330ef2057c34c8505108a175c76f84a49ba71e34404880b184e2d646e98d8704ca2a6a6e9c64b0d3218b42828dd29dcb2a746dd895b16aa2cac5458a249dc7343411b4a918af62cb45484ee18c8a1c7c3874edf8d521f1a353c6a70d522ad276eca9b128613cc5fc4b1195022c447634edb880a0fec23a4ed9962211da76bc77b15713b565b487829ba718c44228dd29da7378c768cdf919e938ee71489dc87db07dc1f681f703ea08ac2538e3a9d9f0d0c766c3a31b7d3b2e25384ac9d93021c4574ec7868614aa71dc2c9080215c2362ceef1a9226945c589cd0d8a3aec755888718ca388e7248e291c69388654e850d0f362bfa278c17309e131de6e0807a968701fc268446794ba1f9467f446599f6340c49c8b4286671e344048d8714c2192c350423d9c6e39220ebccd503ae335a03dc9470fda368a01fca9f15420bf4456803f00f600bc199823d08ce101c0ad846518ed37d611e82391957022428c42658b1a32aa12dcd251a4e099412d4dd59bea33524c5ccd50d66335a406c6350cd1161e4018587101923fe4c588fe88a3114447f4999931626624b6c4511331147628e896c92d714744b549a19baa26826a4cdd51c4533d66ea8e208f3f1e7c67b44439a92110a670cce119e9333644a8ccc88a7114c5504dc78b2e371a6f4c9771bd127ce44089f28b27164c54d4d939b262a82574c59515d134ae3368d2a8aff10bc55084310afe148262dc0cb18b52f5e0478bd6886710cc71d4ced99da2a6a2ffc5ff15392f4e5e989449d8b) (ReplayFast.packedGroup 6 0x98e394826284cb22141324abb957638f2789cc7f15513c4600e801903a53c3e011801f03a53c3654f86e91ad13c2e3cb878f0469361651282370fba2cea51bc2cf146e280a29ac5351b093c26553841915e2108a783caa512ea28d451d4c7798ee2a82508c1eb0952284423a4f0594ba2daa781c297105d35165188d449e03200477fcbb915413bf63758efc8dc3053431982188c7f18fc31887b68dbf1b8436f8cec82df09140e3816e957738fc1c08aba9dfb233446885f48ddf2a74283859d0ddd3bee01d88a69df30b3c1b44641913a226c32084e69def2c6c4184ef5885e2c12779c1e904920862308c3c90c2122d63bd88b5096613dc2a08a248e871d0c5544d699ad22a7a778caa914ea22543a1c74316ce2eba775c6c31dd328d443e457f92ae294c3f28895160507e65548a550afd06f60de81f910a93b9e03b8aea9dc33a747254edf8dfa122443d4edd954e3b6e218863c9da71bf451a8dce836706cc3fe4ea98b12353a74fc8f311f62ad274ac7c117e93a1e3fa8e149d0b27ac67f4e838daa126a291c9570a45137e4ab84de9d03391c5854bf38d862fca73cc9e10381363e550842f0032006c6c74e6f84960af2736c4bd045e134c388405f80be08ca716ca351c3322545f246e794c21b9a708c28904312e562208b9497f729d46e7436b97f60daa594cd030d9e347c594415f93d6057a707c597071d380e5308e6e9bdb1b043fd4deb8cde10626f4ca9d144a2f1c28185f09ba72a9c0bb843b1ba310a420e4daf972227ca6d3caa707d2176a639c86718e5367e69f822a8e431c8438f486b9b8221aa6c2c5570ff5289e3f08a269afb2aa45298d369af70d0c66347d7885e1f5a697c96307922a2a66ec3bb1b7d33661e38497102532e62c289a2993b255c6c389229763004c00b83f3176131f632686a4957b129470c8236846308a411882188e872aa43668c7c8c2320741cb44b79b961d0c6f28cf5133638d44d089a91579127e55488830c210ac624f82b1096d2d760c38b5c99373b0c4964c058ac2235a5fbc0630cad2f1e4e189c51a852eee0bb881086af0d941ab8476976b1e3c2d44bb3897a2fd25d8c449176a2d7420c4ba78792369a5aec18304552cae697844284c71c9466e8262937726fc59e89ba9647323476946418c8218c465c4b19953613dc2fe88b4961f2a6c2c88edc952313dc45a49bd9bf2268229ec53d153925ae3f68dc290df2a7c32880f3082f1c1c20b870e90d7375c3f689d48fa32a7c52a86510a2a2e9c07984178266105a3a0cb191762375237dc86b0df51ce659582368d8b1174766457f8d9a21f228ecbbf1a9d105e4de8b73032608da1c5cb0118410d8628e838a828712f45fb41258ef616540e140b3824a0b0a03ec4bb152100fe01f8aa480cb2a7c3c686b712d500fe65983f90f3e03e455389ed007e105c728807d089211040e7843b088e375c75187ed0caa3b0c0a186d907e20fcc7488a9b18562f2c6418cdf1a1225ec3a080b31a761fd41c480651466291c67d8d031a3e1fbc6a388ff133e1f446888d7b082a323c6f18df913421b146d18ddf1b963704767406586861b643e6894306421ce41f883f3103a0abc3f28dbf071e258c03281e90d020e9467f8b5b0492367a0a1caa700fa11240bb803f0f9a0d840f481431536250c1c48a0d086215fc27c84f71a7e129c1f68321144a223c4ba8a808fa31f9452e8e110e732edc52e846704ca1ce23a0ca9b0882112436c8bb713da2a7c3f28a5d08ce099470887399be236b432784bb045e2e44754453d92c22dea1c4caab15390d86553807d08820e2203ec417007e2a9c4f6807d07e22c3c1f9853d0e7210e4222874115361b646dd83f307e21e4c2c4836116563ac21b0cdbb03d23a041a184890d020d841cc896316b91d0654e8eb08e7327b436c8b0f1b7614f40f483f307e22aac3f28a9d103a1a044b889bf180a179a29ecb0f071327b43e8407d882e00fc3e68aa713da0e2454d894317660d0c0f484890d022a0460683ed12ea01f41908dbb0a7a10e457487391536250c19083431aee08dc59183611b7e1e4c5954739953a36fc1b08e8109ee2fe229ec9751b762a6c4a1886f1cd20ce45db8803046e193411784f70a0a2efc29e8e9b0ba6176439c8741020a11ca5d9c389080d2aae4b08aaa965b1f944b08bb290df1f945298975167636ec4378a24963f1e4c3358a61195a33624b7c96f09b12c762858cc095e7293c31e486f897621ba424c0a716550e26553803f1536250c54f87cd13da099442486511bd21f9452e838901023844512897913b5212654f878d0ffe2e4453086c90c961a645938848957339145e341438292050a557c7931cf12ab66478de29523141442c496f8fbe29824b5ca9f0c8a1c5c548494f89762b0c437c50516291f3e296822e870b1e34336850707091ede5308af28c2f2cb42bd445382f2365220bcaa7007e27b420b8453153616543db86d9100207a449589571d721f946dd868114e629bc4df89c309b6238427b86168f6f20040f48a8114ea3ae2340ca5309523b1a2ebc81d016d0d861d28361073a3a7a2a1c8391881114e0f48b0f08671264606441793da2a7c0af803f15362a9c3e6848906862c3c4008a9f0f1a165449589571d72298c53a8a7314de2c440f581f703ea2c24340822b02fe18f4218842f106a)))) (q (q (ReplayFast.packedGroup 6 0x2ec54e895b154e165c0d986d9154a34dc421874d14622a2c6498f1f1bd21cee4f68bba85fb324c54d849f14a6313c17e8aa90746227c1cc896311362a7454d8a530e9a145c54587e50a122a3c2fe8a2516750bf67418e6b1dbe2f3c67d8bc9017631045b489670f3e341c4bd8a9d1536329c5948465088623fc5548aa5145e28c41d1889f0732258c5538c931ca206cc36c8597131e1e3c54f8d110c4624ec49e8c8f05fa178e2248bba85fb2aa45528a31145e02ec54e8aa719263c7c2cb86d903662a6c4c7878b14d61cec3a787e5113e0e8c70a8eed1d86375c6f1899b0b0a37e467a82fd1c3a368c6ef8dcb1b86161c273826718ba3be403f8ced0bc635144f084d8989f2a945548a530db23c4c4278a31145e1d344c7ca9d12c23c7c5458de913c22dfc34b8a8e919b2dfc54745bf80fe33b219bcdbb046d06ce5538f37066e1d543b28aa719261b64552859714a629b453880bf017a02ec3328a9b153a16fc4668647036616ac79d48cd954e324c36c8bea83672a7452984e70a0e2a3c2fb8efd0ad208046bc81b28b7f0cdc05d8755153a1d942644337954e324c36c8aa50b2e0cdc04680910c9a02fc05e80bb0cca2a6c54e8aa90f26294c39486d5189e18c4741884f0dd6263c46685be8d532aa436a8d7c866f3ce45508aa719261b645528597017e02f405d866515362a74554879314a63cf454e879310922aa45298aa5113622742738a610a0e2a3c23986a90bf6358419b4f39954e324c36c8aa50b2e02fc05e80bb0cca2a6c54e8aa90f26294c42483a31e723cfc273889f0a0e0e6454789630bf61bbc51288d09e7f1b6454d8a9d0f262aa45298f3d9e26213c3ad8f3b8a1a1aa2468c8d116751aa64248a53153a2a3c23985fb144a2cec3ee82371b761aa44f48d449e732a743c988491552294c6be895b112a389c5458f13144a2cec3f187dd0a2e08dc2838dbb151e278c6a24bcf979e2a9a59bc88f166e22925e7cbcf0d863cde5548f3587e60fc462e4bcf979e2a6a799c79310913bf654e87dd1df92f3e36c8aa504e6165c05f80bd01762a745538c930cca2aa451a8a531d0621f43aa8a6d14e22f3c2fd85fd147610744f68de8979f02f405f86651552226c05d8a9d0a9a324c13985971e66226c54e854d154a28d43bd86d900c22f3c2188ba11e6a271c6d24f3588622a74552888f112210bc3198aa1045e1f2428385f6979f10745e789ed0a8237a2799cc5d04ce08bc2848a8e947710c42178a3b15412a3e5478a9c919b2344466883c9bd32a744b08de903813cc62b08a9285f737e417d4f1d9d3e38fa771c54119d92f3e78e8bce8b3714ec2cd4d6f93da3c224f3c7e514b2279c4df4a1f9a363b8a50dcd8712ae214a0c6c18d031e1bda507c22f17222c723cacaa1085e364a24dca9d079235bc05a80b90cca227c54d8dbf0776383c6de8a1b141e285c50f8d4f10460a4c3c0889d1136298470187b507460e9476f8769153e2a843ca839f092e126c21c8f08893707a454d8a071436287c7798249029a2bac24d8caf154a01fc117856909e61762797cb4d0ff13cb640484de9e572a744b08bb49e5305fc5bb4f278e1e04cc383456d832220ac2b68704858327a41604cd98552111466c4efb8a1e011c5f84ee19552297c52e847b03f62a7a6aeca5d0fca26da5b6c22f0fbe35ca524c82f04f62aea4cbcaa3097521be6058e9483e72a7c289855d14ba194459380f3046e28943ee89c083b321bc5248763153616540f987530b221d9c3ae858d0b2e162454e8997154221bc26a897113d6159c6cf850514a635ec0ec84e70c9a276c41c8a9f0a2a15746ae4a4995520f9c1a18a8883b3294c3f289eb03b2213c37e83e716da2a7c593865109b6276a4cbcecf065a2aa41a389fb066121be54d81f313d6162454e858d0b221d743a9876309aa20e4436ca9f14ba21ba320cb4d1065152e1e2839d072913565148aa483e713542cb81f30a4305f454e82ab149107ce552827d03e62a7426ac589153507ce55489750b2e1d9c0be82ab04ea07cc5548e3b0eba165c3a9889f065a2a8454d859103c62a7c26a87db10c20c1c27388c110d913562c88aa9113e2a844ba875d0b2e1d4c3b18767153e295443d854b09ce19043278cc909aa264c4cb855d0a4121b632784cc8a4321b42904e3b8eba168c55485a518db12f46be4b998eca1d6c74142398112159411c47bf97221efa40fc80b12ae169444a881f18d90bf67488e3713523b8417e481f93d6169440f8aa1101619b455389370fca255c285842f1542214c42f82d506463bea585cb0b1c76391a40fc5a50cda13b453a88950b4a2e6440587e512ae207c06889eb10bd3b665548ed908f13c96329815d0e0d292613e8a489e472a9c22083e708413c8655383eb0831132628689eb09913c7e4f3896905813bde5508ef710693c762508ced1e3700ec5504f19953a162c4ad856a9e2f02242914f158f3e32cc1fc4bcf979e2a6a6cfc3c912c61f9426c440787ce101a5aecb5d1b3d01f6053807c9767024c5d94b1f963e2a72390c21f0e412e565ca8aa6944f25dc5134e9592ee3a52639cc7315412ec65d88aa6976b2ed454e4b1d8cda2c725ddcbbb154d3b1e7638aa896232c445544e2793d2389a2becaa90afa11d2741caa910f62d8441f45ab8b562aa2394c66b1d05185e54f86170e1d) (q (ReplayFast.packedGroup 6 0x2a9a3dcc0b50f7118863108a9c92ff023c5d9463f92fe18fa232c95b08c93d263ff8a26963b200c58e4a1f8cc2287a7a3c59b047d3d0640288931d292e5e4008b9683f325d40fc4e0b92f6382a228cd4708a1382e70584509e7f2da44b34cf38aca29746794f39892e0922264c66b0f261322435c86b1541184e431861311651ee61a287b898bf2a6c2ca85890b1a164454e87e51e72139c1178aa51e762f5c62f4f3b9722317a79cc66b153616542cb8343065a2a843f2858d0b223ce479d8f3f0c9e2a9c25e840717d53cfe36684bd1e7e3d047a2caa71e870f9c2ed4f418f1a27ac0f98aa49e7f12f43278bea9e77139c1178b9117ae2a9279cca9b0b22163452984bd1e762a9c2cb89710b2a0d0c1968aa1153e101c79c822f0c9a12f45f54f398fca226c3ff89eb1e722b1279ec64d17d528165048a0518393cee54d8ae89e7326fc0b683389e6f191c562c58715893cd64f580809e5f298476b4f1d9552220c52b85aa976702542738bb296632cc45544f0b8ee22cd43b94f0793da10fc42e4b4d954a28d44ba8f07046e2d3462d4f03953a141c3c98a8e93e725dc4f981b1176d161e2c38852929f20044a74bdf97be368a77ec89f15513bce009800d08bd3b8e3288e849bb7122423fc3e708fd274e6d18ddb1b42274a770c66b1a693b2e54f879b0c961eca75acaa9113a1d0a51fca531dd5130625d84c113d6141451f4e9f954e05dc7914e79891e0a441d288b69cef39dc54e4a41954a18cc5204e6f94be294c2be4e6b879202ec1a1839a8e4b1c941258a9e96ef0fcc1f8881c96630f9c22145d98ef60a4c5988aa7153e2aa40f48a8107e60d0c1f8881d0f7219945278ec70926125c2ec8e6b073604245bb8e4c9cd70e8c726caab154117661a1881d0f72293c24481e90bae009c0238dd107760e941ce8aa111563bcc1248ab309f2066457582a3058601fc30185d892cb1e4c5398a5912c9374621c8dd092cb27a44b24d2b8a1a1e6c43247218a1a1c82403c8071a55390636b89f88dcf145c3734e0b9652351a2c1c6070b052e6654d8595173114ae44c852a97132e241c84cef99de39b2700c29f04f120ae21b843d156515b6550809909ee15b441580f70d3537f600c8021185137a6700893a9bc71de43c08ab48c7315dc31c4d759aea2a9a6bccf03157534063f289eb1a0134e678e8e3c8aa31f942a849fd92ea2fca4cec34b13f9266e4cd899d1b42378a69bcbdb153934ce4ae87e11b0e214a68ecbcb0f0521962b2872192c217e238fcaa7085e3c8a317c86510c61c84317871e889f113c5504d158b2a3902655c5951a9d2dc6553842f083d113e25d844f16e12e1e646899f1bc616145c347c9954a1f244e38b36994f345420a4c9398e6219c27b8f2e98bf3b3c55048b58ad222d259bcb37154918fe0468091012a1b5431f4c4f8db20f9c59d4c05913e22546de4bcf92ea35f25e3c6cd177b20e454f4b999c162a6a5c2c29d05522aca589c9ed1aa91f563ea87bd1ae529ae68e8d3294cb1bac36f49879bae1fb472646e1829a261c37049e199f6188c532496f813225ba17dcaa11b82323417d45dd8a8e17724c7c78114da2ef24b7c0a71bf9178e2f18aa6927b1bac3a642fb9d22375c3f68de3133e0bea1fdc6d913da0fec4df486f82a61d5654e85f10bea0224785454f9392191c2a74529953a28945e38eb484e7271c4e48dfe83672a744ad8793165a0e2c286880b1012158458f84c9045d02fe13881b315021d545508a9b017e21bc05f81b304e602ec294486f81762a6c54e8793154a25d45298da504031f746bc8201060d14a65538a9d05fa379c4b0850d0fb214a426c47558366348a3a6c77b1dc517a65508619085e363c7198232846336540a482308b0f03dc42e433392ea39a217ecaa70bd109b611b8ab70aba1c4a11ac96312b639ea0adca9f0f1e159458b40bf817e34e454f40bf953602fc0ad81b304e62e7c55080bb154e2a744b0850d0f2614642b08a7b083214a40b1843f12dd056e55281b30dfa1f944e4864713d6161c2a78ee0817f08d405f81b304e6165c05d8a9d12c214343c98519151e15840ad87930a1a2a9c53d8edd0a52346c0b0866d0cd62e120adc15b154108d606781b3154a1d3405d8a9d12c227ac3aa897912ee28a42848b1f0666283c77f415b954e344c3c980cf019614a453d8a1e817f2aa424c81b304e209b405f80bb05fa34e454e815b12c232ac11a475593d636ec552474d81762a744b085610a31161e3238e84896f1fd45894465912e3012221caa9093215f21bcc48f18bd0bf67658aa885bf0b3416f41b3954e06cc79a423f845e18ec43742279c7a0de471f4221848227fa0d9c0bb154e06cc36c8aa504e209b42cb8aa905fa1d7c3aa8a6d14e2324c54d8aa914a62a744b0898f1516089c11089c5145e37a45c9887d0ca61a5c5ba85ed153e02244608e6f047d0bf67768aa9179e33ec5e480bb18822da44b3879f1a0e25ec54e8ec3154e06cc36c8e91154a165c17e8aa11b82324c54d8ea30caa127c70a8ca71652266478f8587146228bc4c7874d0f1e1e2c6be8e6b153e344472884651276188c221893d191a278471484b68b0f2aa45cc8e831e26161c36a84e693c338f471f88f31d3e15dc73c474f8d2e1a3c5aa42fd955202ec55381b30db22a942cb82fd15362aa45298aa9112a) (ReplayFast.packedGroup 6 0x28ee5508f0515522a9c34a817713f6393c3f28a5314762aa45298aa113f60e8c6df83471e6f2ecc5524a3b953a25842818a8b154a28d45128bb914760fee1fd841c9e0b393c5508ecf16011f3e28587ce9deb02fc7474e4f9c9e3a7e0af8aa49c9f3a345548aa5153e1f941a1868f13d6393a746ce5f15490a961528f5a9cbf1b0c53a8e2c9c9f33fc52f854497f320a45fc4d4d9c2a3b4249fcda31a91218e49f88630ff1184e4a886128f77165453a87ba992b371c64a4cdd8746175a484c90909652e566e58b94992b33742e94bfd8c9e119a5cccb031d1926ee07589ba972b37947b44b79954e31ec5ca404b9816012a231c0eb01ce118a01dc03b1731185630a874c85f73bbc3678d4705f52a460758a909377039c25040cf814e032c0678b4c927b3bbc62f8eec911f02fc69d48758ffe3532437cef515411eee44a804a8e3f0f9c5fe8aa48e030d0c1d180b68dff2a7c68886231cbd18e63118d4a8bff16ac4c68b3a8bbb1f842c345d5954e1124784454f9b963d3a231c77b0bb90dae6a88b9c804b0094552405f927a2a6a026c9611e09012e49a8b96804b009454e87bb012602547758ecf1a9a2a82012c025009625fa012c7ff1542012c3dd8343074600941cc404b8f76066c3e08aa106860e8c1cc89631c9d00964bf854f0096258c0268025109a017a11dcdcd128d017e4c0808f012a15242ad8a25111e07042188e9e809b00944dd896300962a7c4c087e11402281c461884d080e26d44df816d09b500962a789bb153e317c4b18aa100961eec4c087e11d9e0e8c54d89eb10aa214c0d88177085e2ee45dd871f0dfe11c42358025007e0b44026828b0bf621bc11940258a9e2a843f088550f7626ec54f8a9b1d9e317c02f828b0bf600943aa81530e01017e0258981009b28940e0404b93d62de43ff8aa103361eec2a789810fc20d0c76783a3065a2a741cc850312c6215443a887101fe0434026805f086228341f38a9b0b2e17fc78f804b0ba9017e5198981111e0d0c55083a30732258c7678c5f0f3217543c08a9a809b1f843dd8b7906861ffc55083a30732258c7678a9d0a06215443c810d0a9e09ec4dd842f0049012e3c08638804b0d0c55083a30732258c1968ecf153e28345ee8b0508c611c423580250cca165c025804d0eaa0dac11d815300bd2de63dd87e10b0e258c6a68aa11cf526ee44d8f4915421eec2a78ecf06860e8c1cc896302ee2a6c54e878f18be26043f08273085e1c8c4dd83e716f11eee0478093012a39b43dd8143953e134c4c08a55028626344f588090fc227043248f648f771cdc0f589570afe0d0c3f08ad9154220242a7873b93021cec2c38a2503823d8c6ed4737812a023c0498e6d130229d470c898d080e27ac0e0454f8a9e2fac39b8aa10a9e064e52a86510d9a1e34203898113d61f844e087ff00fa023c04a8f27032608dc27387ba97d7101c54f47378e6e2a742a7899d9d9e023c04980951cda0b4c1f38269154a28641d1899d15e51cde2a783e713d61cdc219caab1542344c6518a9f08651cde4f5850d18be153c2f5c3e70fc207a454f8737192a2fac2f58d1309b22a825f5c50d1e55153e2a7896992d2226c7678aa11e922a924b4c7e11302023c04a84d3101227ac5298beb12ab255c79b451b94aa146a2a7caa5153627ac4c081c1153a3dc45558aa104d2153c376c34f15e5153e04989eb153a14346998f7115562a842a7896312aa25a4707842f1a4629443c98f728a9f271c3f089eb0a9e2a7428686ec9ee73a942884f7193d63dbc3f08aa50a9e26045298e691bce2a6a376c7930dd93dbe36c8aa707ce2fac1f98aa50c8e27ac3f182691ede226c52988091ec93dbe40e889b1e922a847474ee394aa3b8a091cf3b1892048c6ea4d4d8f82322a50fca9d0a1a287c69b46ed953a16243764c259a9a30927b6c9bd0e7e26827b5ccb317953b9e1238ee69ed33b4467a873e9e3705f413e8274898719ac26144f989f23c6a5e5cbcb19be338457a8d1c9ecf1bf451a84789ecb255c5624f6394be12644df4f61913e3c4a7afce7f1ea7352c69886231ea52abe3368aae935f25d455489af153e126436c857112ea3d765548342935f26bc7af897912ee022c7ae8f349ebf158c5144f5d8db2176a7adc0bf04e93d667a586ce9eaf19b41e84f55893207a46ed49af935e1b6478446fb8df62ada4d9c8970aa126be4ba89af0db210142be49af936626bc0f58f5112ea07a4554494f92ae253a7a9cd0f18912bce5798aa69ea32a7c3c6870695e710bc5794ed5953e34443118d19165536be6d7822e96d32da466f8ce115ea3b526fdcbc91c1537e679e8f4b08a325ec367845083033cfc0c04cf59bf633d26a4cdfb1a9126866fd89a0991f37e46a4499b991e266a6f2cc8f1bc93236646899a9e9f32346f24d319a62105278acf151a0d3d3678a8d0881f33c5407c479f8f3e341a7a5c79f1a113cf63cf80f883c3078449c4f3b83c224ea641c1e11a092f2e5e58c8292cf2f2c4b34b6996d2320a3eac7d5045d28de51b8aa09dd7361c79d4ee18d7e3b82295c52b155134ce04a8d3281031b2c364808096db361c5b647bf812a1efa309c93f0c25260e4c18f3c9ba3374455346e18c661b826fec01f1bf92f3e5e78aa88e9b1d3454d4e339c662a823beca430ef92ece7758aa880fb026403e43ad875a))) (q (q (ReplayFast.packedGroup 6 0x3cc4e18a251d4a147c3094f7d95362a945508875163a145c52b897113d625d43f286510c56276c512855d11b205543894f3f95362a8458e8aa510ea145c54f878d1d033adc7be4ddb9d2e3ab47bf8e811e7d152e54d80bf1f0e07c41a1840707ce376c54f8495092238840be8d3f0a953e1e7c38a9d173e39322a5ce010a963e26331882b08413e1e5528f8903d6078c54f878d173e2a8443a8f8b153e1e347c34f8b9d6a3df27c4caa5107202fc78d8797173e2a8443a8bc71f1222747beca611ef93e265528839017e3c6c3cb8bc7153e1d0c7c3c7651ef9186e093861b1af1128608684a09d03195475d46f78dee361c4f58a57112a255c37b87e51d02272456243619d5a273c1b04f819ebe078665981e09eff19544434f7d93d625d40f94f7b8e8a3cea7b2c7e1097a27ac28d4f5f8c721d026d1c9a71c2a323c7b08e1d15da368c00d8d7895df06f45774e8194ae27ac3f28651097a2702315c50512e2179a30fc61f0c55323e71489a71c6238dc7b047419a1e346454f8d4b0e823d7a622cf4d0d9d2e4e2bc80d49583295c5c946fb8df62b021bdcc8f0e7e1fb4622437586ea0dec55949dd9c2a30bc740812b9c7a38fc1c089dd06fa04ac435436192a60d82026c7e50099345e68b8c1a809716540254b5392c22d4c2a44f3f92a63cfa725ce971c9524b66eb899f12d632321b0c3611d7624b27b0cb8b18ca27346c489531d763cfe06a892d925a15e24e7c901139d3ab64808eac910f221c4e74e4b910e3ab271bce371c95269e71a89a69e7b3cf44c24ef79e7a25ea07cc0f912f52f265e4897a92a73bb44a94ee19dda10d22bcceed0af13ace77789529cf33bbc2bc471f8db21c7a118c1e5046137b67b08aa89927324c5504d838f263b82295c8950a551efe04987be9a930d045014b9d973a2a9a0f0cc7103c134fe2168e78990719bc3914c719796320a2c1c51f0b052ff62c289a497bf345c6d14703954237043814bb18a9a3cba5d1c8011b7d265e54f8a5d14ce265a5c9c56311ad2e2668b8d7896b3260c507485990aa2d6442c47db8fb621841834b239b822a846eb87ed16451c0e6e5898689c32a945238d83144a1c0a15bc2b709c12c3e54d858901963df239fcc8f0e7e352230dcc590c36315a556cdd7155a26ca551cdcd1bbe2f7a520cd270e4a349200dc0190036309251fcaa912ea28fa4d9ced112d62e520fcc1f9155123d64fb8f1c8aaf155c29b8dec87f70fec50641c5888205dc0e246f794ba158c4d9446390fe31c202fcf6500be118c2c68aa513e61f3a231c6f7153e1adc7b2805f1286118c34a8a6714ba2a8c25d87cb15491bde37b8aa90d86017c40dcb6f15491bde286805f1eca2a944f98eb30ef63d945538aa502ee2a7402f854711ea0d0c4f9894308c61bdc02f8f65154a220c0c08c708def2a94523894308c6151c3bd8b0f10362e2452086330dee28925c4c22f04a22e1e33286148def053c37b4a41954a25e45204a91955225d42738a3e93cf067c5ae46df8dbe32ba4e9c9351711252e4e98e1c80bf017c552886300be3adc580805f154a163434a86c11eca2a9c0bb87e50a7609443bd88f5127b19944f5868f0d1233fc3b981fb1cdd23d669f80b909f213742e94863955228d4529889d12ea16aa02fcaa500be1a5e554897514a628d42d5889b0f9d060652980a70196191c5d1405f954a0fe40c086c31dde1adc7bd8aa51d223b0c1a18f650fda19547288e291c2a3a8c7c0805f0b2e1624574875d065a310c6eb8d3b1b823cfc4318b8719662da202fcaa503023e043f28f650d2a1a5c7bd8aa5068606047c08f650d7e2e4435b8a9f0fca2a9c2da88f507e20fcc4f5805f0192033443083071cd2231456148f5954a0d0c0c0884d8fca28443a7c9eb0d1e33fa34bca9d1b4a14243e489c710c20c1c6ac89d713b2279c47a8f4916fe230431045b597623dfc5d34181954a06041fcc9770f9d0606552818103b3057c54f41819eca2a9465983f9154e1a547bd8f831f0a375c7488ec306861fb432a8e511c52385475181810b2e162449e81d9065a310c69d8dc116d216d20c0caa51eca06044ec89d71f061f9434a8697154a3d94553884d07e60fc47c1805f138e1d3a34bca9d1b4a271c430830713ce23d45bf862111961a5c73448638a0a20ba426c1810e2b2a9c0bb8edc83033e0c7bd8aa51eca1a543e48da51d9e13fc7bd8aa51eca2a9c7c186950f9236947678dc10e8a3e146eb8e910fda1c542c4893d1886076469d81cf1e7e3b0c32a8e511c5238547518c2b0302337c2dac50502be16d238ac6951eca1f246d28aa70e2a0fc41f9805e8e2b0d0c30a8aa7004a1f3a30ac4891b9d13fe54f8a5d154608dc27b84ff0e2a213430a4715953e297455184bb089e3bdc431894b0f8208bc32786170e2a2e4a30acbfd172116d64178b8680bf20743bd850f09ba2a4411b805f0c2a32442da84f9010e2d727c2c343154e11245d881771efe35d45d387c91b493e0e5528f8193921d3a533ca9f14ba299a7bfc3f10ba93df6066805e9ef73d947bccaa50f9e3dde4498f489eeb07ec1524f739b5219925c3cf591bf2351c5c34f659eca3da47b2858d0d2a1b045508e4f0ef60d0c19680bf1ee31a243b94f699552227479bcaa914a627ec79b4f659542393c7828aa91476165c7a7c591065a12f41a38a531e6d) (ReplayFast.packedGroup 6 0x2a7c54e879b0ba229542b3896316ea07e42b28507193e08ba1bdc0bb19490d861ce839a86b7156c2b5423d8e7e269c7b08c8f096e2bb20fcc6d11d9507ce05d8700810330ac1ad8a9a809726946178b8b03f100fe54d804b154a07cc550803f047a0994553808102be2aa41f381e9088508f601f8aa9153e07a458881f315421fb4615896719f61e7c7b58b291dee37044cc8dd7133e340c76a8d65137a344468c803f153e012c3fa8cc3154a32cc68e8ea30caa2a9c5558123153a310c381883906f634ec4d2854b10d6387c11e8e291c622ae437b408193d627cc530808083e72a941b0815f007e2a9c2028aa506c200fc5548aa702be0f9c0fb8f0913da10bc52881f315e609a404041f382be2aa41f381e906d612b2040c15f0f1a26bc04081f286c30d8401f8aa9153e07a455384b106d710bc1b541238c4633ec6a58e0d1a76150c0914361954e00fc5548a9f03d22a941b08aa90c891bde7618bc5139a3acc06a8e791d222afa1b0caa7154a00fc54d86f7007e2aa4767435b953a31045d28de8807f012c54d8aa706c21cac550888304ca38843dd87790f7e0f9c1a18f091b7e0d6c01f4779963a3d945ac472b86c22a940af8b9f15360d8455386cd0ef22a94710878d02be0f9c6898c1d0e551de6553836115362a940af8ef10ef1184e51988f486c32a9c3df836115362a7c5528a9d0b121e4c309884913d625d451281c1080d1efe02587bf1692206a3dfc49f15490d8654d804b06c21b5c36a89dd1106287447b87bf154123de1b089dd1536012c5a486d70daa220c47b8ece958b257c7134a0390ea283a4eecaa500960d845a4849e8f7f283c3ef87be91ef16544978c9c86c30d845538a9f080e2a6c0258aa706c22a942bb8cf115421cae53a8ece86c3012c40d41f99d2e0d82025caa703f22a9454d804b0def2a743c985891552388442486130fca2a7c51284db83d21a046278a80809707e45548aa509b6012c0f481d880972a9426d81f91552012c767864589120d0c3f289571a0227ac23c847714be1b647428dbb0c9a302c5cc8b03158a33f44a78d8710de09440178c7489b707e455483e70096136c0fb8f0915e600441a48a03080227fa26dc1f90096101655483e7091211dc1a4834b15e5012e54d81f915522a841a18b1d09b612245528405126a20044ab8c93009615147aa89eb1b9e297c36c8644880b3854615896719f61e7c7b584db1a7637ec7148a9b03f22aa45508343163a12245528e510fca10140f48f550f721a040af8e8518ea191c05c862b105e0bee76182fa880b27ac5548489153e3adc3c6815f14522c441f381eb11ee07cc2028dea8c8b1f9437b89b480972aa454f878d02be0f9c76c8a6303d6191458e872b009519165398a6f153e1e340f583e712ae200448c8f09161227b44a78645164e2c5c30b866b0ac618bc50787df1e0d1cae3358c1c89b707e454d84db07122a8454e8589155202fc0d98e8e89b707e426d8aa48def2e643268c0a89b72aa40f8848906863b644a841f983f22a9a198c5890f26184a091cc2b1536048c62441f9954a2a6c0fc89dd0dee0cc44ba89eb0b2a1eec4ab889503820ce46dd81b31a021f9452983a31e2e1cac4f58a9f03c6320426d827b19fa195c2178bdc8e5729d46ad89eb0afe136c56285051012216428b872b1d4a2f52198c33103f22a6c2ca81b2866327740fc8a75153622541d186f7153e2a9420387b9085e0c2c5de880b1012145c1984bbd8f762ef41348c8b04560b4c6d84bbd979e2b8e40f85168def07e453a8a9b154a1e343668ae313de307433586f695c72a940af8b9f13bb07e4496ca9b0fe71eec55041f9954a33ec6158f6b1a06259c3cf8b291dee2a6c0fc897513d638540af81c11b762a7c6888ed5138e188c68c88ff125a379c2c285771542370c76787f313d625d46dd81c1138e379c4a8c15f17791fce69d8d4b1bae372c6ef8e15155a38a432a8ea31ca23a447618da31a2e323a2bbc9eb12ea36ec0e089c71bce057c54f87e513062c7443a84e70a2e2d645df8535046e12ec28284f710aa20e44af89511d4a208c53685690aee1cc635685248c27156c2fd87208adb1b343a1889b1d6a380a198c9750661152e54f86231a2233ec6158a9b0dfe3604091cb0d1e76048c066874488bf30bc6ed41f9954a2a6c0fc8407153e1e343668779154221d474041f99c2a30ac4b38cfb0f3e3dac2a58d3b1bf62ca46a3892d0b0a38a47288aa51bae340c6618a9b03f20e8c2178779153e3444311830b1a32352c55689a71d862e740bf866f0d8a117c22e8a9d1882165c6548ba50f262a2c39887f31966048c6c08aa31c3a38c471b8c65178a15b44f58d1a8adb20bc6178e3883f32a841c48e290a963cfc3118aa519f62774688878d15362a9455088750c2619ac5df8b1d0a2e298427385351e7e1ee4185866f173a10c452b8f7d01722b8c63d845d1ade35b44ba865113b607e4512898d0ad927767618e151856259c3cf8f6b1a7637ec5948d47125a161459189a71ca2340c68c8d4b0e0638747188e3718ca2f1471c8e151a7630ac7b58d031a32352c3818e1d1c62330c4ee8cb31a3938e67488dda8ef310bc1d18e21173a36fc0bf817908b9184e5528aa110ea2a6c58e854b1c7229b4538851714ae3cfc3dc8f7d01722f6463d87791e1227b44ba865113b6)) (q (ReplayFast.packedGroup 6 0x18ac775882f09820334397813f0ece34ec6e08aa515422a6c05983430962057c6888c2b12ce3cf44b6858d0b2228a42968daf1c2a16547288e291ed63d2c17d435d95022a940598673154e04fc5508a9b068612c4296867d079235b46e3877b0db20fcc1f88ba70bae207448e891312323d042df86bb046e080452f847906ba3b243328a4f04823bec455822f09f213a235dc74d098b0544262467d95422a6c0598343154e371c54e8b0f0f26212411b8a8115362a840598aa50fba2a7458783431b8e1e4c4248a250d02313a33bc8b5153519ce5528a9f02be02cc54f8aa515362a841ce8b1089bb2f6405a80b90cde298433287e3196e33fa1ddc56919d904fe5508a9b163a04fc05984dd027e02cc54d8aa107762a9226ec98314a6139c4fe8aa487772a9c5f5839d90ea2c7426184e70d76283a15bca5d0ca21e34136413f954e2a6c059877b027e2a845528343163a2b14555852d153a2c440af8a9f09020adc3ff8ba3172235645df83bb073a14ec28e880f19da174c3be80bf02fa380440a85690dee2cdc1e686d90cc618f215bc13f154a2a8454d80b3154e2aac54e8b11158a1f94540868107e60fc47428c4f103a271426e89710efa179c29385690d1619dc15b461f93d61f946dd86470db239bc74244c193d61f9403e852d163a130411b861f0fb625dc51488c7117a35645df8a928c3f27ac3f2807d0982289411b8b3b118a1f6a30dcd19194d16fe550861f1535124e2328c64827f2a9454d80b309262a741e48343027e1b0c72f861a827f124c54e85bf154e0d0c240813f19b202fc735817d06c20e94339413f954e16fc2498a9d15362a840598343079212c42968ae90ef635b46a786c1027e18ec7a0823f14c213cc66083d30b261db4648868b144a1b74349867d16aa203436c823708ea1f7469446739ba209e2249c0b309262a6c3c98d830d8634d43368aa5146a2f82249caa7068616fc2408a9b154202cc5528ae91b061b7c66c817d017e374424988070ce51b7e0598a9b1b061e4c5508b0f154e2ba42df8343096239cc7548f570cde1b046ac8aa50f8209a45148a9b047e1f8c37083f3174e21245128c4f166e297c52c8a4d13b2275c7b38b7f0dbd1b8654d8aa51e123b4c76d8a110ef2358453286588ce73d04605823f1ab23cc2249c7b507220e9413c44818902124c23c4279970a09e4559461f89ee2a5453b86408c3736f47078d4e8bb31e3468a45bf954a2a7c56d815e89d32a6c29d84e8882f335c5978673082d16d630d8f3a892f277c58544659d3a38da21cce29134d05be0a5816e85132bac1b68bf706d102ce0598231954e2b6c1f385db007d075669d888f194105ce13e81731ee904fe1e48a8116ee159a07dc725169503a6538879c816702cc5508aab01f63b1c52f8aa701d20fc41f986d9153602cc2c48aa515421e4c10081d515422a9407d8ec714be122424d80e90db20804059879315361624370813f10921efc51282370c8e170a0eaceb112c227ac1988dbb16f904fe55383f10f72293c6e88ec707e20fcc69f834309122a6c3dc881d0bb219941b0804711563ce427c8b4315d503ee3408aa7093603a41f883f30db22a6c0598589154a2a843c9820101f63ac44b0833103022df207dc6810db208043c98aa70b1229d4403895b1e8222544b28ccd1a8203ec41c86e7108e119207dc8490f7e08dc6dd863f13c608fc6a28e7681d32a9c5508aa515362a042bb85b5181a2a94540897514be2a9c54d80b315423c2421c87790f2608046d28a9b0b12122460686eb01d2114c0bc823104520a4c2df8aea81d3125c2498a811a7e0d0c55283c9107203a41a18a9b079235b4606848904f62c64546829300fe3a2c57582df1e720e742eb40e9846e156c0748bfb12b622547a088070dce04fc72040e98f6a159c7588f39156603ec07482df05120b0c0ea8e8a8b6b2a040598129953e1b3453c40b38b6a2a9c0948a9d01662a041f983f1103a3b1c52f8aa1154a1f944b889eb19fe1a3c26c45b5954e04a40bb8a9d01662a041f983f1103a3b1c69f834309122a845528a9b15d211244e980b71ba210741ce85b51e7207622daca9b15d601c45ae84f90342336a094ca9d154e02cc54083f307e220747638d3f068612245508a9b007e0f2457489d3016e0e7424d87b90926125c63a8a4f008e374408788ab1e7204a427c8c9715d5126e54f8e9e81672a9c1a18a9d15422a9454d80b3125a15dc2da8aa681672a9c69f834309122a745508aa5007e0f24059892c85471eec54d40b389360e3c3da80b5017219946068f091ade111421c88f5092609245598aeb0512187c15180770c32052475882df0466075405948f592ea2a7c47a851b0f8206745fa48f59d6e298425b486b816a1cd2370cf410f1e16543288807184e33cc1258aeb00fe30241178a2914c21edc70386e0906f09f405f8836903732cc6388cfb1f011efe54e895b15151de64f68dba8e57297c62747018dae227442746f790020e3a1b0c3c506c1191600d8b888c3f090c708423d847a2f7c6d1412799f6310c5b48d031a322a74615861f1a9634c414d8de1024e3cea262c12f0989187e5b48d0318562a6c68c8d4b1a6229047bd461d853630a22a1c1eb14f112de54f86cd153e1e343e844ad8f3e3bda221cc5918ae1d1430e861e810302046c0440586f6) (ReplayFast.packedGroup 6 0x7a454d807b15422a7c092858f0cda19ac5308c0b0c763a545524127821605f4305804b03f6126a091caa90245042e552810b155201ec51a804b03d6048e4ba8c6e8217042c5548a9b0096048c0f5807b15d2353c53889750ef62a8409f8a35147e075444f84f3044e32541e486f31ada19dc657412383c609c4202410b955210fc54d8aa100f63c242c886d9024504266158a9b153a31045d28f3a80f72a9403d8109153e3bc40af823082132a6c550807b009607a43dd8aa880f72a94025807b03d22a7c0af823100f730ac4b38cfb095a37040a98d3b12da39443cf8aa5009607ac5508a9b155204fc03d8a5702ba375c01f87ed133e15b47108b1d02be29c4553810b19663a4470a8bcb021216145948d0f1a8e2c8c21c8b8b02de310c09387031c3a25d432889eb13b627242218f3b1d8634fc2208e511ba613041e683c51c52096c6c0812e82df1e3452b85890aca34ac286896103f21ecc0ad86eb09ce1a44577410983ca04220aec07b154a2a9c0ae859102bd057654d8e2100f72a845528aa900f62a6c5538577007e012c54f81e515562a74084caa702ee176c6d38109173901ee0258a9f03ca2a6c55281eb00f605745508aa914a625d410083c910ea2d644f587e50302163444e8535038212ec11b85ff0b563ac44c484f70682362a0aec07b0b222a9a03dc1531a7630ac4b38cfb0f3e1b3c6a38a9b153a2e946208cb31ad6206c6e08dcb1bca2a842a5807b0e7e2a942df8e151c3a1194256896d191a3db421c8e5118ca2f147488aa11552294c4ba8a9d0f261624761813f066225844f587e51e3e14a44e08647153a16244b0896f1ca220bc22f8e9c82a72a6c02581f1154a078c5508153007e2aa4137826b02ba07b455381ef0aee29ec63d804507d22d745ce819f07fe07120aece21153d054e0f1827103e23294554812982522a72059caa9092e213a025caa71536012c0598aa90fe5012e0258aa4827f28c44ec898e8207054c0b7404b8096057c54d80b300962aa4550839d15362a8402580b315521b3452b82b10b2200fc2eb8103188634fc3f68dd71b8230ac4b38cb317963d2c77b8cfb165226644cf8d3b1a8e35944de8e91088205dc7618e291ca2374c2ed8da713f62e7479084c1047a0f341e28e1504b63b444d38b8b0212343c09387031c3a38c4097813f1b0216d4617410b9552099430941098f7205741578c7b16ba01140cf81c482071e342b28f25088205dc6d38b9d1e42130408581030212071443589e68563012c7108a9a847b2aa45198f1c809702cc5508a9b009614b458e8a90844f25d45298201019e0bea0eac52d1521048e54e854d0f26162451a86c310ea14345018f2f0c7e18cc0be85f71aea28aa025caa10166012c6598cfb153e048c41c8d3b15362aa42bb8e5115d22a840598ec31b8230ac4b38bcb1e963bdc7ac89991a063b5464685bf1c2a16146888d19153e188c6a58b951b963794554897514a608047518a9b163a060443a89830a2e1d145ac8b5309ce14d4621898b179a1bfc74889470479048e059804b15422aa44ba8a5304022a6c0c08de68097012c091803f15362a7c69f815d08820acc6e985db09820ff44b183c50c35048e2c8804b95422a7455580b3009616fc70a404b9a2230ac6598bcb19f6340c68c8a9f153635ac0918dc112ce3d6476a8b951b962a743c9858918822a840258e1d00f6152c44781d50ace330c69785748097394402580b315523a446e08d11185632cc5e58cfb1a06346454f8a9b1ad6048c6e589671eb23b546f28f4b1dee26646468f6d1c52269c5c58ec314da29c454e85890f262124718813f185e38f471f882f11e623ec35382270a1a1a7a025c0b30b7e385454d8c2b19662f2c4b38f5919f6340c76a8d6b1a22346454f81231b82372c6f28f4b1dee26646468f6d0562330c54e87930b123104550804b1c3a01ec2a58575111e19ca025cdc11a2230ac6598bcb19f6340c68c8a9f153635ac0918dcb12ce3d6476a8de51e963bdc4cc8c8d1eda38a405985bf1c2a2e54554897514a61c0432a8a9d0b121e4c4248e51154238c42328c651d863a44025882f0c7e280a339cd2f0acd15d669f8a9b153a2e946598c2b1ad631046888a9f0a96278469d888f19aa335c0eb8dd504fa3c6c2b381dd00ee19d41548574856337046e58a9d1c5216fc70a8b95134e089e2df8d3f1c2a2a7c158815d039e05dc67d8e5103aa3a4437f8ec30baa37445c58c7707fa3874718813f185e089c4b0861b849237d22ebc0bf05563c6a2dfcaa914a625d451988830b5508f67148655047916461e4843f0983159c78480b5017231ea24bcb6710810b8e1a082e2825f38c4748812f027e27543228c2e827f119409f43bb9a2230ac6208c710c350d766388d18827f31946ed412f9d222a9470f84651c6231946ed8c2f1d0e125a059caa1154a02cc0978065154e187c0678b30825f2a6c059877b027e2a84552812f14e228545058a6d10ea317c1ae8aa70ce6101a1aecb590fca14ec1dd8b3a85f72a6c54e8b0f0f261ce2097ca81154a0d743398aa715422a6c059834309620bec1c487e50db20fcc1f8881d0c5625c4260874d02a204bc34088d889832c7429684c1046e1ffc77582010fb6356429d88bf11961fea17dc673154e2a845528a9b01660d0c258835d0b2e16242c68a9d0a5a))))) (q (q (q (ReplayFast.packedGroup 6 0x2f4c714820e83bf048c54d85950ef6081c6d9804b15b62a9c1b280bf02fa09f4691826b1626124c32d8aa50db22a741048dbb0f2e1b0437186e5144a08dc6c28ee50d7622e414d8a5f0ca61e540ef86570a5608e42d6446d953e37dc75b865114ba3a8435b878d0b221c3c6cb8c830fc61be2231c65704710d961038a9b0ef616540918db319560f443b68aa50d7e1b0454e82e580962b6c55385f70686088433e863b06ca0fc416782e50d261a2c7378cfe875b178c02543659536330411f420f95da110c3394207840e048c107835780962a6c5748ecf1cf60c3e4b1835a841f081c59a8a9b0ef6150410742ff95361dec2a089350b26174a113ca9b153a1e4c3df420f9216244c48c84b30989082654d8a9d0b123cca103caa50096048c55382091d9e2a6c7478597153a1e4c4248adb085e14b4512830f1c2a089c3368d97190611b42708dbb16aa2af410787cb0d06293452c82071199089e54d830f1c2a151c0258123154e08247678e8f0b2e2a741d6879310921dec73a83a306862b6c21781e90a22187c512804b154e08dc3e587dd044e0c8c17f836506ae1cac23c430f8096048c55382091cf610bc187866f06bb0c4c20e430f824608240258e8f075a178c2968ecf1536165c54e87930ef639d45d28c411c5213747288c2b0ada2b6c7518f6b12ce07a42888ed703861b0468886cf1bf23a441ae8d47194e266c30f8a9b153a1e4c42485b7105e08dc65c87dd171627341ce80d51cf20ffc6c48c6515da2e546e189eb17223b12104c2091549071654d85470ef624bc07e8a47038a2bf423143078f86316a104ca9b0ef608240918307061e19b411089350d210c3e0918a9b166a1dec110893507a61a42183c2090096048c2fb8307061e048c56d84d193d636ea183c123009608242fb8307061f1b641878f08860f08dc3ee812300962a6c296877b041217dc36e89350f9220a440b882509a213a43ea8307048218dc22c83a317020b3c33e46dd8442048a348c4f709d219da187c04b0cfa0c3c6a4422180962a9c2fb8343074619f41f88a371e110826552820915362a742c5804b0246256c5378a730f2614a44248adb154e10bc33787650eb2365c641841d0b363cbc1328ee50fc608dc6c286830f7a29343788a8f166e232c36e8b7e8413012c0918a9b153a162c3c98849154e39d453a8aa512b62b6c21781e9041202fc3af8d231626177436c8ee51b76364c32982371b0a0a6c52f865713fe08e4794850f0de108260918a9d1cea07a45528adb0c3e2a6c54e858b0096048c2f18aa51dae1b0434882210a5a1e4c4248a7314de2b6c6c286df149a26541048b6c8dbf2a7473a8a9b03d2162c4ad8a6f14e61e4c2948849046e361452f8a4d041235643de88b906863222110caa70246012c54e8a75154a14b454d858b12b629bc53987930a52212456d86df0ebe348c589859b0db236ec59b82371b0a1ef452f8221045d1b7e54e8a9b154a14b42c5895b14de29cc3c9852910923b5c3608691166e1b7c31a823703a2182a36fc6e511211b7610387fc8d772a6c403867684132a743c98a9b1e06141c5bf820908e51a46025812315362a7476b86c11cea07a453a8aa50bee1b6451482411961175e54e895b154e175c7a1467d86863372091caa914a6012c54d86c3154a048c51f8a3502ba0d1c44e83a3072236fc05f8f2f153919de296823e8ce723f471889cd157219ca2fbcaa707e6106a2c3c9eb153e19443c686b70c2e17dc26bca7309ad10e654f852d13d619443c686b714ce10e424b89571d6e1f9452e89af181608bc6c385870fa609b2339cd89073a0ffc73c80d48c37125c5148b6c8c272a740d9c5a10365182e4ad850d13d61f946c3885e8bef1bec55b407b80f62a9a21cc95713d62a7c0328eb71bee19446ae8d871e6a15746af843886bb32cc1ae45dd8a5a201c7a345d39816155c11f4123955228d4091426b954e05f4135449384fa05f47ad42b385662e2c60d84930ba504965538025103e132c09245d79536017c5da44a192ae1f9454d8587094214ec6c3407b887e01ea2e9cd89110e16d61ff8405172516463bd8c788b1f2a9c025842f02ee1c8a2bbc6d912ea2a222bacd8907fd15b67b58f4c8a970c8c3e5437995da11943fa837889bb223c74744d792b2389a113c227009512864dd885501fe1282260ca9d095b258450f449792ae340222fc96b16bd0d6e54e85fb06b5110e11d894a8873177411b43b7983625ac4a543799c2a306a159ce2905650a461db829106f1101675d8ee087ff3aec64d43fd9b9a37921cecec31d650bee7618952856f26f44d342b39342269a158c585134d09c64de89a284df1adc15b426b83c620da132c43f0ef1096e3808aa8847b0d0c6f64227904e20842e941e787ce1f5a0e2c04b1536250c5fc419f955228bc5258842830301c40f3828882df2a9c2178a4f17390576554889b12fa16aa0a9cc7b0fad04be05e8ef2824f0b3c171407d913e2254196407b98f62dc2025c04b00fa07a403d8aa115362c74085c1d5154901f6550807b00fa3adc5c8852d154901f654f8aa102161e3403d8065009607ac6fb87e513d6265c293807d118e0adc3ed8aa4824b207c26b410b954e042c092804b15b62a940f48a9b00f61dec02581eb153e39d475b878d14ba194454e84dd19490496093810b0096) (q (ReplayFast.packedGroup 6 0x73c328804b007600fc5898b2f154a2dcc5f18bd106362a7c52e8aa7009600ec0e7803f085e09f41bd8a9d0a86030207dc07d14ea077a03ec07d154a049424f407d83be01f40f38125154e20e454e807d03d62a944ba8a5300762a9c54d827d161a3c3c78884930f2e03ec44a895b0b16210c0ca86fd0c3903ee0e78aa7007600fc03e81eb09260aa4529804b16261e741488aa512ea10bc13e8cd719aa1abc0ee86b5161a2cbc0978153074625d40eb8f0f19aa0a2c066855b03a6115c168837506020dc40cc8347047a34b456b819f146201fc07d85831569054e6ea8d851dce054c37e824102ba145a0f3c6cd153d077e0928aa881830a2c0e982d1153e2cbc7888cd5153a077c1318ad703320e8c180407d954a25d4529803b039e00fc553804b153609f466b8cd500be079c0f18dfd0b8a04940598cc7112a01f460280c1061e32620f3c97514a6073c54f8a790ca22a7460280b303ce2c4c20b84b683bf2a7c328879b0ab21c220e2ca2f1551070e44a8aa8832b1efc733418f927e3a8c32a82b2831b00ec01f4173830a0a9207dc24b01f62a7a092c1731536012c5538125153a00ec01f818d031e2a941a1857703e21a040f38b131b7608246c2418f953a17ec2ad835b1e320eca092c173153a049459683ac831b08d4025417389e22a945538025007600fc02581e712a1049601d8025031a00fc278804b154e009409283f107e631747478917031a00ec01f8a9d009a05cc54f418d80962a9c012812507e20fcc62e8e8f122e244448f83e7154a0d0c2bb81f10d022a6c0f98a9d06b61e4c4248d77046e2c4c6dd4125804a348c02541239552228c36b884e82173b4467a8da108bd03f621f8f20817f02fc196405f93f63b7a012c025007608c2012c05f004a042c13d820901f9042e02f804b02160d341a7846f15e503f601d803f01fa012c55385f7085e2a944ba83a319ba0fc416782df1a92344c6b78f090c7a0c0c25b830103d20652085c03b154a017c4ba8c5f14a6009401f8aa700962a6c085805f112a012c1d18aa512ea294c55287e513d632a45cc410b9d9e39ec1ab8a9d12c628946c2879305822cec6dd89e3085e14346418a8f09d611cc2888a050c0223240c782bd1bc503f602585f701f9017e01d8025007e017a07ecaa7009635446dc405f954a057c54f81e9154e012c540805f07e20fcc33e820880bf2a940af8a9f03d22a9c02580fd0d022a0430f86d907e20fcc6c2867d044e0d5a012c10b00960094767805f06860e8c3f28ca902460eb42c7812482472254560410b804a2a7c025812317710096025805f06860e8c0128a9d154a017c4ba8a5301fa0d0c02583a315362a7c0f48bb9177611ac4f6833903820ccc654865313921bac3478754804b2a743c78aa512ea03f45538a9b19523cac29e82730a1221441ea802516a503f60258a9b0b2e1654747405f954a057c2448343153e373c091848906862a7c6e786d903d22a7c2a28a5f154a2a6c4f5861f1cd2379a01dcaa501fa2aa401d859700be012c4788a3e81fb00ec2cb805f1d1e012a01dc05f00960e8c01d80fd1b7e0d1c79b40fd954a012c54d803b15522a742a686c300be28fc44f889b065a02fc797403b954a012c02f8ecf153a3a3c05f8a9b00760d0c1d18ca906b60824512804b154e017c7678a9d1cea1f9426d403b80762a9c54d80250d862ec202fca9b0b2a03f402f8aa503e200ec55380bf038a3c6c30982a7087103f601d84970215017e01d89eb15361dec02f861303862a9401d805f031a2a6c3bd89eb0a5a128424b8c0b066a2a9c3f280fd0aae1b0451282050e3e34a40f4857c81fb00ec02f8a9b0ef627ac29684a1092e302c309833500962a9c21789570fca3bac33b861b045e0e8c169826903be03f45818a5f1b6227fa0e1ca9f1d6e070c2ec866b14de12847758586840b1a0c3458f0a83bf2a9c0258b3103fe05ba0c6ca9b0ef600ec4f5852d0942125c60584d712ae1f945538bf110a621647968a1b1c26356429d855714de241c27484b309f208144378e25046e1a7c3538a3d0319017e54d877b007627ac24b89570fca2a9c552852d1816128402f88531e5a286c7808d590aae1c7c343868d1e1507160f88aa7017e05cc78d8a9f0556175a091caa700961ee47b940fd93d625dc3e9833680bf2a9c54d8f4300bd00ee553812300762a6c103804b15d23bd47678e7b153a0f44337842f06b900ee01d80cd0132032c54d8595040e048c113826f153e09ac65586bf154a0bfc110403b840e2a6c1078a9b0b2a077c497877b0a8e03f4025803b154e35546918aa5038a1b6443782650a95083e2ec8a9f02462a6c2ca877b040e36cc0ef892f0a8e03f4025803b154e32ac55286bf0d82071443783230f96083c7ab866d153a0b943b6420f948e2a6c51483071c25077e0258aa7085e2a6c2ca877b040e048c56d846d0246012c56d8e15154e10bc54d85950ef6081c6d981df0cde2cfc6cb8c83083a2a94132820f04d61d6c54e82091dca166c6cc895b0bba289411b86530d061f8c3ca8f630536118c27d420f80962a9c2178d9702462a9461583ad19863a44641866d15b63dac54d8595040e259c69d85d91c2637e46228f411a8e370c3ca8c8d04422a7454d8ba51a22397c32a8cb3167e3a8c2ca8c2b1882082477283bb1af219c45ca8cd717fa) (ReplayFast.packedGroup 6 0xec31181e104e61b3c59581231c2a009c6218a9d19f630ac05f827101822ab203ec7e5154a0b9454f8027153a01f2012c7e5154a0b9454f833313d60b0454d80f9010205cc59d89c3046208ec6e1830f05fe283c1838025021212ec11b8e290ad213dc282820715d9042e55282df0fca0b9454f8d11066627ac1608a9b01f21d14040803b0c46078413986cf1656048c70a802718862a7467d8c2b02162ab41fe80c186f634ec6f48d80817f0edc1fe89b308c902063118027153a07846a5807d84d634ea017c027153a2a9c0cd804a804f01f43c98a9b0b120ccc55289eb01f200bc16086eb0e421584044833102e60a8c13d8de713161f944da8653046239740258aa7085e049c01d8cfb04e62f2411a86cf03c22a7c3118b2b11fe34ec6a5899b024638546598c2b07461ee40138333154a27ac07c8a9b005e0b04375807d066205cc15181f30fca26d4286831b0f2616243368b1d09de0204159867b1d4a21c42924027845e09a417f8a4f1b863a445ca80fb171602fc63284651836110c5af86ff1bae3474719802719860abc786402f953608d454f804b018208240178241163a02043dc8b78805f1e4c54d8589018217f43908561041208d454f8aa706160cc44f5850d12c21f9402581d104120ccc55289eb01f22a9c25d8879024221bc017818f045e298463e41d190aa10fc0e8804b177613220e8c22f031e066e0bf8026831f09a43dc822a81830ccc55289eb01f22a6c19887e502e6289411b89c10c9a03040c6818f107612ec0e8822701020c0a0c7caa70182063421f804b085e063c337841c831f03044f587e51ace0cdc0c68333154a05cc54d8331144a27043268aa70606063c17f8794831f01f43c989eb0182143434e8a9b0b120acc3f28333154a05cc1988a25138219346b3818d01f208dc0258aa7085e0c6c0918235153e0adc15e818f060609a40cd87fd11de378c35a8335149e01ec0178112866f200c040433580960e8c37e803b03030d140c040c1954e11040bb804b1021009601280c08667009425a431b804a01fa187c025027f04fc5544307804a096a181c02504790c0601285fe85ff009411c42e5804a3b8c5544231804a08c2113c025044d0886012822085bf00945e742c1804a083a102c02504090af601285aa83e700940f942b7804a079a159c02503bd0aae01281c2854b00940ca418f804a07120b9c02502a50426012812480fb009401d8273046a1b3c0f08a9f0c462cac6888cfb04d632cc0848e0d154e09f40b98cc318562a6c5d2807d188227841fe804b031a1fdc5e488ff13362c4c0938e91024638545528153096a2e7c0c78dbb0476370c1008de6846b15944b082350fca12e4152804b074636fc54c42a58096165c1964235804a070c02641e183c23104621803b19f62a9c0258c2b196600fc5e58ab11a220e8c6df8291009907860128aa700960a940f08a9d007633ec552815318563dac558842f1a220aac20e8b9d0fca27b411a42ab954e012c0bf81790d890a9601f8aa683c300ec67d8c2b15362e940f0402f805e012a138ce2906f2191457641979c52065a131ce9118ca23f405fcea3154a3a4432a80be840f1cc469c419784e20adc3fa8d4c824f00fc72840fb9c2a38a415840f98c8e1f944e48e85135e276a05fc9cd0aea098a040c025154e023c10280fb154a0634040866d0b3a2a841d182a506f6062407e824a81033a446e1803b19f63c5407c89eb070a1b3c4cc808f01f6188c6888c2b1ed62ac45958c8d031a2c1c54d866d0a121e4c34e8aaf0c8e081c2ce8e29040a394455081231c2a090422e80bf1a76077c6a581970f02153c5ca82b71716020441786b11a71020601d8cfb18563dac5588d4b031a09bc7288aa10746370c5768c65110e098c1ff8d891c963a8c61781271c6218440408442854b00ec0f2879303be0a4c0a48ad7048e0a92060c19f0b1a0304554426384c6009417d42a5807617a2151cd85154905ce0f1817281fb03f4553412382460092131c26301a90a461a88efc84e700ec67d8c2b12ce1e7a137c6551549098e2bc802481f703ec554424b81d22aa203fc07f155108f65a98aa8847321d455442358a362aa2118c9831551089e4bf8aa8844333bc554420f86662aa2103cf1f1551081640f8aa883e7070455441e789ce2aa20efc5111551067e44e8aa8832b1b5c554415392ea2aa2092ca711551048e2df8aa481f7132454f85d11e6903a654e879313d625d45298e690981030636b853480ff294c4f480e8807f012c5528025085e2aa444a881f12ea294c2d58a7502461aa45b6898d0fca00fc0bb83fa807f009455482a3007600fc0258aa5004a01fc0938ef1153e0c2c5e781eb1552294c44a897514ea210c37e83a3085e363c719865715d601c4527822b005e009c01d803f153a2a6c4ad8aa10a3213242b0860b064621ba03fcaa5004a3bc454f803b179e07ac5548a53112a25d453a88430dfa3b9c518804b07461b5c36a8a9b0b2a135c01f842f0182023c7a087e31b1e38cc2f485ff1676195c03f40c1954a00945e78aa915c50096092802480ff0a4c5758d730ad201fc484407d809601f436c8d2280fb2a9c03e80c103c6124c3cb826b165e335c66a86ab154a04945548a5301f636143b38a9b153a17ec2ad862081f72e7c02540c180962e7c54f80fb14ba))) (q (q (ReplayFast.packedGroup 6 0x3621f2c8b315690f8e475855b11b90f7e74b8ea687bb046454e43db83da07bc11543d9810a026a1eace61077e398a1e7c20901b50f2e62c8c57026204d4119406980d222ba024c04906790eee1d38390876f0f2416c42038406237a1d9c13b0aba127454f426b953a159446e84cf04d620f21d8c4a5046e1f6447043ad815e0e9c1ca40ff905a03fc41a43a98a021a7408285f086bf0d7c54f43a3815202b4115438793da112442943858f8a1c421c1caa1085e00dc4564375845e298416a4139838e0cfa09bc139026e2aca172c85310ae06d4172437180560b020acc14902b222c2198c0a906610d960a48171116104ce099814f10790d7e2ac87190af62cf4467435d84fe02bc0f1827486af122437e883e86ab02b418742c1851e0b0219ec02b015a05d4455433b8f1e2a7a0fec1ff03fa08aa198c28f00da0362194c1c7039608ca18dc06d05ed0c46147814903490c3e016818711550c3658d8039126e0b02183c0e115a6036a180ce891cca0c02181c2050662390a102c205065238ba102c2050636386a102c20506223822102c205061e37ca102c205061a3772102c307060623e41028d90860f0c1c6e443038eee102c1818d5683a30944009845903a10cd633687930b3a1da216dc2db06690ce67578ec08017002c67443378016339a19acc47076100ee01d8cd085ff00ec667400b8076002c66942f385fe32ea01dc3350f5a10241fa803b05e6321219ac2ff197d0cce17f8cbc866338ac194ce1706373814188cdef061f3764186cdc5060f0814183830d1b1a1d446ce430d8f0a36aa183cdb51b6d08161818205060e354c3f88d62860f1e1c6b843039a7a2502180c301079e39c2180c5811cf90bfe1f1840300760f9204ec2510a7214ca033c25100da019a043c251013a021c03342f994ea1fa217bc2510ccd0afe1d482bf085612aa09ec13d15390bd63858a9e85770aec22d42f18bde2a72177c40d08222aca01dc3d9007631846318c5918ae066c08f8c41188e30c417a80a5982a02c460b403b85e2310417b803b014a0bd46198c1907061d1c177835506521e2419d8bab15962eb217bc2f1188200ec6168c3105ea029660a80a5182d08c63f282308223044454e42f185e2312a01dc2f1189900d6550803500760be2176c0bd03de1cd2002caa105ee001417c42dd88ba0e9c1cb42d9871e2b7c1cc42d781b22b7406b41f381c22b2406e40e587920f2c54e85a881a7053414781a481872234444822e80171ebc3d882d705b20bcc64382dd05fe07cc06982ed061a0c446348c5718d6305400580e5182a315c5f380c283e70d7c60f81f3033630d217fc1f303360e1c61c8c5101a631aa179c3dd05e60bc43d442f398ce1e8c178c2f3186e30d400582f485d71bf4500847c85d30cf44348aa085cf2a7c54e85590bde053c38642e58d3a058c38242df81760e4a163c1770296071c0d54245841208cc01980e2828f09140f2814704350b160518a9c858301e406c4215842a2b4410c42559a4a095469342bd89ce288215bc95d12450ace529889b0fc618320f0c44903c104f6091813d0be5045608a8a9c855f1f6446f42ab897a2882152ca9f112a133452b84cf0e1a05a411b42a382aa08da139c6d30da208ba138c64b045d001e0a78007046d09ae0a8823684c7237c5b088d8849f34941278d26846b1b34554423194a6220c46b422780f209fc06e422187560e442534209822e0464119420780de0362102c2f11afd07ce0698c6883c3112c32386a083a301bc033419b98b2315c5738c2c81a7034c6298c4118860b1c069830d0622314c1628c011822308c069831105da314c1628c55187230ec6168c1f181e066c5ff40d381a60c4418682ed187a30fc616800b18463044601819b97de2f9c56a8be8801730b460a8ae1182d00260058a870011063e0058a85001106360058a83001105ce53f800a82d729a400540038f56000a0b3c7a5001505963d0800a800f197c00341418c4e000a093c6250005048e2b78006821714c400141098a5e000a081c4e5000503062718002817f12bc004409789460022040c3df001101f61ed8008800b0bac002407b85d2001202cc2e70009015e0b5800480a7059c002404b82ca0012000c141000100fe04b800480770164002402f80ae0012013c0530009005600080150005003e000800f00050096553803f004e2a74012804b1d99009601d818d06820d140128aa70096293c017807a80770d14012804b004e2a746d48b78804b078401d8cfb04e62f24552817306662a6c09187e5046227ac1728e15167603e454f86cf1396188c59588ff0102266c06082a50212394471480250206292465c826315da2e540858dc2804b0ccc55287e502460b9454f81091ca201f401d8cfb04e62f24367862303c22cac47f8d1113d60b0454d80f90e8a02044cd8e15004e310c0258c2b031a37a43fb8d8107fa26cc0cb8263004a02fa085c2ff141d04263f28aa501820a944f5817306660aac10283010441030601d8cfb04e62f243f28aa505ca1b3c54f862303c22cac47f80811336048c16f8e51021603ec131807d02161f9455282e5153e188c0608109154a0ccc4f582c1153603e43a287e505ca34440138c43007633ec6158de88213360401240c1954a0b7c3f282e5153e344419989eb05822a6c07c87450102) (ReplayFast.packedGroup 6 0x19942538682810f07fc043429985321212379ca2917da08ba372c50510f22c52371c49f04651b862d285a309e228a436fc7c317e918b6318862c8dbb143c1014601953a180461046d398b2165c62b46cb83361e0a35fca2513b51aee01b83ab01b11a8e2448079042d11ee248847a876b0ed406f46a18b463ae20ceca9d01620f42001c19d1136000a01dc03b19ed17a60fd85e887bb16541ee43d9803e0f620c2c1e303091a7e287879701de17c222fc45f1289010e54e811900851a6e24485908d27193c0874305860a0b62341c06d010d0f2e62c8c570d060f2a087ca9f0aca043a348c9c90c862d52346c103045d16b6433850510bd032e06585ac88bf117c4e8468b89760bd22a5ccad0a951a0e14d8596835b06b40c3467d8f1e1fa233dc9011d5514c62aa80a30a6119ce14f83db04e9155605880af0ed113e601b84f8813b155404e4669938a270c54e87930a1a17c43308d428ccf07d40fb822a8cbf0a84161465b829606b232cc039006e20b231ac649139218d438b866889fb26a472481750a8e13f2314c6291a091916592872c8c4f38c460d46258c52341468c430f811215aa022c045013e0c3a1e0c2950782342a0b8c56102e111ee241847a81e703cc51245ad813212942ad85ac8c431b4430fc64b0c59169e4b085a68c3b258c4ad82d88c33293455a461183ea36522e1ccb300a111b6355869e88d7140411b403d8c92170a014c02900790fd60798236814b1f944b0856514ba2d6a028cceb014a0142181cd9b19d6029423643019b3602946758bc106022b941fa8b8d0606394a22fc0a519d611aa102cd9b19d602945e08204833702940cd421999d6117a005cceb001633e201ec03d115506ae55083ab0705015e0a581ab00ae0862303cd2d00f115b65548a350ad9181654e895d17b518062af8d8685cb198417245ff9a3e1fba2f9c0af07560e422f7c79305fd086e30c8657046601dc10d45e9854e05f414180a104e9091e14782468bbb052c0d745d98792028c1c945d78792028c1cb4463814a118a2e8c3a701460e520c3c14d0cb1060e0c18187094d17161e183a1072516de08c85b68b7716ec427446d978211b45c68ae507ea0c0c72b43cf893e0f3a2ddcb45108505b60b6869a85cb25741724485890a22da2dbc031060d150640585408b4f0f8c1d8411180e6038a042c085022113d608b8538807713d4662803b19c5167e1a183ba8b371bf4519836c8b2f182430782368b2702bc2b3459180f20a3c2c7c21315ee08422c5c039051e06b219dc79704ea078c19d436f8aca2e0a03dc78d0cde1da202cc05900f60dba275c92b126e13ac0318368840f08ac1d1820685c30b84164404782fe011a2c3c3b9006e0b5a0e6c1cd03922aca2c1c91d072116064ad8963072515ee03c82128aef349412f8d268aa7123c45b454b8f1e1da20d4c92b1116248a07bc10d01ee17d209cc14d0c6a04e40d4445788ae26c229fc457135913d601d8ce488db11b45e1445b9cb6116a001c00313e90f6601083d8830b09fc0578185148913ce1f8854a808f027c023441789e613d420b438592ee0e120b8c6c10a7e27e20acc17102b1089e1d3822683a300340e84115808a045216dc2db153d14de36085530a6e27e22b7c333126115b6361883e8ad31994164455794662aa22a6c7cd1541152e55486d918dd151e72c845a8a871e3417245418a160b9229ec883155114ee05780e287ef02bc06e40eb820a03ac35143e184fe085a05ec0bd115d0f5605780de82eb0f544d64115813e05d4101405187c20fdc0284111953a044456781148a7301cc0f945359c8a14ce5e18e5508d914c63c78a9c8a5f1db45a3876a85eb25742868856835706b456681aa84ab233c59c82f4849f09541278ab287b308241ec4371874e02b41b8452b953e2e0c58b826a8a372a7c2b186d309990bbe08d811d05de082228cc1e30ce913e614181a685472c5c46782a311b500d60028035046513de0bc81a489e316942d1822e89df022446b44eb926e24ac1b644e9829a212a087c78f0e0d010e021810e834b10bc0d244e58d8628e451641a5806e06921eec5a707ba037a271c149051e084a270caa107720e0a26ec0530411136e019823289af24dc4958368898b08bc25e87e3100a230a25bc56314c112ce3c689ee87bb16841ee44af8efe069a255c2cf0455128e03b836c89430e9c1a3839080ab036402a80da893f069402581a680a7084c02982168927046c08e8ab285572aa452a82aa88c7066c231840b1881122e22e83ba88fb12241b443d587aa26aa180cb8f07aa0c02236c3d512910cce5c6833285e72e34179403b971a00ea235cb8d07ea1cca102c3f515ca2e3410243f7971a0fd41fb43e1971a0fd41f04463971a0fd4245419b971a0fd40cd445f801625ca22dc3d51249115e1ea8928831306240c5822a81bf037c56380dc88ab018c119444b94ae2ea220bc28f01b1104606d8ad101bd091e039824704350cde01b83b905810bfe3b687710b3a145a16dc78f0d960b6a005cb8d066e1e9c17f800a881b02bc1dd4041808200a445542d58b3e141c16a440b98b2047c62b4409874e0e6a023c047040700ac45541bf837e080a201c6070c0a2ad2041c5650e2501a6041806887af295c5b542db8abe1c1a0cdc2db03360f5a1fac455007216ea013c0dd004e)) (q (ReplayFast.packedGroup 6 0x2a9c2208bba85a30b4421786e287b30e8c1ec435f953e1adc3c7835e8f3b1e7455340b7875602da3f8c7d50ccd0ea654e8b4f075208da277c06d0e7d02d605a84ef115d1fbe2b288d88fd30fcc6ca47e7851e19fa3ecc0790ce91f5e46988d083ff2a9c0bb811503fe18f23eac3b90f790c9e19382488fa701e408cc1190062038a0ddc177006e10bc5dd81bb034d044608b8110800b2a8401b842f075600122e4ca4f0839170e2e487fa87df170c49d415987de05623e8c3a70e651f2e4f58ca28f07118c3c147c787561cca2f6c5ed01b90ade40082b68f8b255c3ef88d687670ecc46e45a9953a1e6c2d447c199aa335c35786b5156913a62748aa48f7f28944e046438d9a21ea1b4c6fd00f20da2274c14d09d22d9c4524601953a1e3c30043f5912a2264544436593da11244db87dd14c20fd206bc13501ad020e3c7808282af055c1b2462d8c8618b2318c63111491ef603c84891df1104e33286d91af90b9628682e4881f227453e4131826201d406b42ef953e1b34087425d85de103c209849284b32a743c985a10715095e12e825904ba095c21d425988760964119410d8cc217c408682368f670b4c5528553944a25d445c41c7885e071c08943bd877a154a189c9ed0fce0c4a2b6caa912ea15b2165c9610fca2c0c46b84bb0ac22e4416547b183d607ec53c47af8aba23ac47147ad953a15944ad878f0b4220f23d5ca9d0a1a25843cd856505e10a1e14388b68ea71f645ad44d592ba20046a044c581621314554859f098a2aa4290875d0ea61d8c2d085a30b4a2a742f48a9f0a26157426a8aa514ba19444f580f381e6276a262caa50f5602c42cf89750f5a1eac3ae87630ece16842d185a51c5a2a742bd85e9029a2a7c66484c509e11eb63d580b10b2a167a3d5ca530eba02c43b38aa512ea35f466383ba8f5301e43bf47459552220c3a247a7874e17d237bc94d1e45111e3fc8640887710ec2238ab28a43148405886f70eef16842cf452181621bdc290470987e6129a37bcaa515521bdc44f8e3b01620eea37bcaa912ea02c43b381db19422a7a113c0af044d1b8605184108c0f142c2f3421380f2084c30384891085060e0c185e48d430d0c3ac45f584121ddc119413b82aa04ec38444d987e60fc41d1859f1106200426c415182a204ec2fa44d988de0fcc1f883a3154a0e9c1c884d90b4a0e4453a8a271d3513661c8839b14ea1bda1bac22f0a0e0dd2189c96306261362339c03b19660bca073c0e7154112f643f86e088f72214350427784ee19ca162c08d097907de4ab82c480e307dc038434b88f62aa214cc3bd0531095612a8a9e810f0d2c04345f58bea2a720b8c88502e10af604780951552294c15e47a5806e0c42174c03901b10aee17482ba8f471bf451a84a980f2138a175c1eb0dfa282423b42bf89520baa140c281057d1e864ba8c7e8f3f01841d1479d831210623cacaa90cce2a0232ecaa1085e00dc1dc865d093e13841678a4e8d1b12240f4807906d20db40298063009d154e2168552824f049c34642c592c6258416283948f1301e42c8836905a6061a1e3c3c707311e1e3618a3510f501be07880e2807f0e9c037878701be0db401f84548f0f0e9c037836885c30b3417044a3891a0dfc251478589120d0c1b445d7874e175a3c0c1eb0d9a1b0c33f8a9e8bf302c42ca83368bdb17b408f85f889f310bc27c45698ad208aa043c06f010d1a2e400868a887b10dc21e8492898b161c55087c1098915ee13f848903e215ea3bfc1f10912014a23ac4a914ae11d2165c9eb1acd036e16582e0806700cc08c80da8a67391c299432598b608da124c32504911a0e34182328efb16942d18e6c8ef3071c19482090eef01d406f44c5912a13120d6c43103590f6603780de84a70f64126825315651ae6361822f13ee18cc3db441f929a107a10ac28f0cae013c0a582148c3f1ae430f477192c6256c1ca476b87d60fa41d14759874e02da0d6c1cb006206b2038c00d08b201c445741db95521b340ed455994aa1564389458780f20a3c2c34755901213c2288c0b1015e14423a8ca4f0e9b10bc2124745955228cc3a247478c7635023a2c9f7107d12f625e8cc8857f123c15f473f851e1aea2f0c6cd19e1177e1d584a7016d0ad615a881284d72e0c13541bf98b21b4c2f085df037d0cae32b832b04911ce6023822a8e670e8c1c846df92ee1b7a398ca9f184e043a027c657009e08ca2fac5f516660bc21cbc3a3072d131e4b18731098e32b2398c963079214aa397c3a307560e6a12ec26104ba08ca23dc3e708f505660fa815880cf07dc033472d8b4a168c379472b8aca12943ee8a5d11c510ae1e38392809f01cc02744159a06304c20a43c188560f02042ca9d022e0212392c76b16661dc2349ca9f14ba1a4a390c60301c51c6601b83ab01b51c4654e878f1bfd1c361f883f3074509ce13981270f651c2e218842f0a9b1534416470792ea1f42382c28f03491c0e48d89190ed11c061d58dbe87430e841e283948d63129435887c68dff23745a888da856f29d415b46fb953a1e4c4008a9d0b42257417a850d1d7d039e52e8df11b5a12ec58a80e710650646286866082db212c0c8816c856f168415b445b9c8a116a172ca9d0f26257417240b7814602da37cc64709490876114821c8def258c0d446838062044a0ffc1e907e6) (ReplayFast.packedGroup 6 0x104c5dd83cb070d01ae161806a867f143c2e843259b96261c70e417392b6174207bca9d0b422a84217803702ee1f944ab880b1b0e05cc270886f0e46153460585370ac2290c1698e2510aa03dc1924173953a1684550842f02ee1f944ab8d8710de1c8c2a6856110aa308443b887302e5071e4bc8aa1085e00dc0bb87e510de1c8c3488855038e0cfa2e8ca9d0b422ed2022c6011b0e09440224173953a1e2c3cc8173137d140e28185fd10c90fe60cd856f141e30b21e5c3f90795156655b855889ff29843f54299885a0a6200cc021003e006405187a686bf34642b7835f0c5110ee1d582cf040d008e011802118490f2e0358aa90876226c44e83ca887701ac51f43d981621d521e5c68f0a161ae2076caa914aa0ef2035c06b03d21852022caa7008a03b21b7c1f508b21fc2076c665177103061b78a9c80d701ac060850301d90d7e78783ca80d703045508aa700d60d0c1ec8bb880d70304550835f154e397c0bb842f006e143c506841d10de0fc41f9842f053200dc1dc8343067a081c397828d00d610ea1afc0c101da03045508aa702ee10bc1af8a2509fd03b654e8aa7154201142178a0d07e20fcc1d1845901da102227fca9f0fca29741fd441388820f9c27f40c1954e03021ecc3f107e61f42060c50f067a03041a18f450fca143454e85d10c7203b605183a707e619941ec80ed03a10306209810301a2030427644138a1a2a7430a80871e8a3ddc6ac87e50a1e0cf420986399cde1d3a30acf4503b113fe0bb874c85870fe47a2424d849a0b0a1fcc3f9154a218c1fc8eb716020fe4552858d0d2a1b0455387e504a21dec08a893c87f32a9434b8737154e1cec5528343109a2a941fc8aa709fe0fcc1f88737092913fe38a8f830e6e2a9431c86950f92369476784ff0e6e2a9431c8f830d2a3e1455386150e770fc41f984948c2b0d0c30a8aa702861f3a39bc6391ef11bb63618aa887a334441e88a9e8c7318e47b486390b1a1a543608aa11c9e1dec1a1832d015e3dc231ccaa11c9e3c145548a3b01623d3a30cc6291da905ce0b986188bd7005c36244958746167a15ac495079a0ad21e8c62907a115fe3148e7e86fb0df40e9443b887612022a6c6d917710ef655489750779113e2278aa0890702bc69d447d926a134c15b443392be216a20dc7931a6d1056311841487a3346431c43bf892a124455942218b420f420f9c07908f903860f980e1077e00e42a64117822e33ec59441939552199c5884143954a226c7a48aa1028609a41a187c707e6106c5504143811e024c04a8e6d02861cdc0f589570afe0d0c3f08ad91542202439d822117d610cc5508221032510ce2198a9d04422672219c22107ce27ac21989eb0a1a07fc2f5822192d2024c4f58a9d0a1a34cc110826915562a8437683ab08361cca110c09313d63dbc54e850d1a660fcc1348aab0746088223fc491090611fa3d0ca9d12b616841b7c78f06dd1e5e0bb842f14451e1e054848a8f0b32cc231477d99861d22021ca9d0792010a0c5c18b00811d561d382c088c7118c66f8ce115ea1e0a22ac36d004e1152358c4e71e25012e27c804b03491a9e47486a70d610cbe0bb8418865711647aa424984920cbc32b424984920caa2b9c6db0d9d087e1498822831f18bc41a418d93d61f9442f400994e200240c7818d043e15cc4fe42e5953a1684172419b8336337c6708af50d951d2626e8ccb19c232cc365472d996615ba10cc2191c15114600586db08a10d9621f83648ce719cc68346df8ce6342201dc03b1a0d1b6e01d8d08801700ec005405180a224e22b7c0511a09118e231856e8667118c199419b833615ba368c43113da108a0ddc1bb154d11be2378aa687b300541ec46bb92c61fba320cc6d155118063aa860086eb32b41ba447b900211ea318c1790fd118b63d08aa88bc3224c3e243bd8f0e2aa21b4ca3306d10a5614a83bc858b1b4416245bb8b762aa2083c50f0f2e041c2f8415792f218b205cc1e502ad00a605c80288b93220436f42e585ca2a72272c6030a7513760cd8332822f2a7c687871d14d501d608b807501c512f633587ea88e30a0c35d43bf877e0372237c42f0b9101c6009807084270eac1c941ff816207fc53a859e83ff2a9c1098431154a25d40ff81eb08e20e3c70c8991132607a43be8a9f14a233221c7c0b10b3d07fe552897514a602c426e8aa5042633c436a84bd11062a9c21889750c8202c40ff8269176e293c76e822195420eac23741ff99e21b5425e87570e92178454f8aa70c8202c46568e9b153a090406081ff0cca27ac34c865308a608842538aa11b3e0e3a26ec59f06860e9c05885a10b2a225454e8bf300f212243c2828f01be0db403184dc84272a944ba8aa714a618c444184e519e228cc0f5828f0f9a061c10944bd8db612f2318c0b10c621fcc54e87768c632a944ba80b115421cb4046809504ce167c2ca8ccd0afe200437e8079074e0b04015803908b20a9c1b4886709760b4c51286308e5b2a8455287e501621cb43fac89509411cb6058872d0b3d1c3e03c84890e1d1fce2fc8ece8e1f07d4271446f88de0e42320c64112ae1f943208895001a004c22c8a530162235c04480668c8302c400680130915113e25d8641089d135e108825f0e1d0a9e55088310ff20b4c26b4085953a028415380848f9b0b4c3e681aa8dc7)))) (q (q (q (ReplayFast.packedGroup 6 0x2a7414e81fb008a02643cd80af0fea1af452e8651154a28d44ba8be51aee116c11b850103fe1d940758a8e854b17cc550429d83f602bc03287f5154a26bc56d845a84db2c241524065853a2a740fd826d154e05f455286350d5613e455080cf155217a4032429d83f609b438b80450f961d6c679426d83f62a940af8aa503f62a9c057878d173e26bc550826d15522aac54e85e9154a27ac3288a5d13b62d044e3855d046e18aa136c1fb14aa1af45cf8aa1154a26bc4f58651015e1e344ed89c704da18aa142c5c11a6d0a0e5af8aa10fda32e45918aed06710836554887d097e18e20fdcaa7086e2a7c106817d1ba22a940fd8283015e05f413a82a9053a0d0c2cf84091cbe0f0c2118284841b2a9c21b8a9f0bd22a747268a9f086e0a0c55380af02fa17a454e83ab006e06944b0820d08e2038c2c4842689032a743c984ac886f2aa405787f51e6d109e54e860302e5108e2408aa888072a9c2138437084501f603e8ab2858b100c162446b8ac208fa0f0c6b30d3a0784235453593b6141451245338caa0ffa27ec9eb0df50d7e653835f161a18920c8ca9d12ba0642258c6370d750d7e620819b06be2a72095caa10fda3854313812a88b72aa452b849488372aa4363889d10f90f7e1f384b1087e106a00dcc1b0036360219cc54718360ce2137c2b11c622bb40ba853508b6392c13783de867338c429a845706710f7e4e785b4867319ec19c82fb01aa15e41ff84fd0a660f7a04ecc27013a08ba29bc5470ae914ce32a8e928a071d2436f44858afe3d4a011ca9d0b121c4200dc023003637821c0cd11153e188c005437d890a2a72195c2b119722e5471e8e3f07020df41e8426194a6260c13041c786160caa066c6ad038d014667d805081330264066442d94ea10b2009c08f01263d92006c00d002513f675e8c9a83a33aec0e844db8c5217fa25ccf89154d014625c8050860717f4181408394ba020a226c0110bd50ad622682b489731e1439642059c52081224acaa90d7a3ba2242c5070b51120e3cb82328897295c3f289eb12ea194431587be83b7076c55443a5938e2f42139ca9f113609cc27340cd819a1af41d240838d6e1c5c3248082886b05f43378c1c874b19443cd8558850b2acc33183a5050a12121e9c50f151d0dfe331841c807b272401e42cb94c21c0a151c3d3046d093e4b0889b049d098e54f8a5709ce0a8c131426189ce0b2a04dca9f045e309c325861680ef01dc130837f013507e60fc8a9e885b1b3433e442594ea329209dca9f0276112a087c1eb03d2043a20dc34f069a1e72181c3030dd5104636c89b4818733ec3c28d03198632cc3c18740813b030c04e440f93d61c1a1fccaa31c390f5e4ba8b9883b725d40ed43cb9d323ab2028cf5f196601421c3c66310561092151c0cd01322a7c52b84e70aba2c245a882a2864f0f1416f43179552295c18b43258dbe1b3a18bc88310810c0e4ad887f0e550bf6208853909b50b1618b82368587298c295412b9c2a14d4299812a80872a740518042808b011455242a1881e08ba131c4cf046d093e3ef83d6849b2a846e08324840b081472383028017002c4c24249801625ea0e8ceef0869071e47286a683071ac4554401380261e1a0b9c41b15390546193824881ef060c553405181ee014209cc1f50c6104b604882c481ef118c2b740ed83920a34150812d049901ae3c785890a050116553804500d62aa43618b6e808b0b0c36c8173153a011470a83a701ee1124076806b81ee0e9c1618173153a011403583f107e60d0c24a83a30ee2012433281fd03a2022437840ed955228fc3618a531cbe226c44f87f5070e10343da83c705b21dac2418e291d460f2c0bb8dd1177610746ba842d049e32cc0768dc112c62ed46888c4109ba002c4c2896d0ae6351c6468585153a2a843e48aa9146a2e843698e5f1ca21b0c7418a3f113622747618eed1d22195409c863315220fe468c8d4b172a38d427e8e3f11821bba09cca6d14e219a444840f782e62a7455581770fca05cc54e8961154206ac01b842f0dc621bc39183cb10aa04e443c8151154210bc0bb87e50dc60f2c0b98a9d12c21c8c42981ab059e0b0c1f983430f8e071c07b4151955228d43d9855b02a2098a161c5d502e63bfc1c44173808a028c0b983cb022a0bf41618aa9147e397c25042fd95420bf455081ab059e021c197c66515e50bf65548a3f113e397c38042c3874e0d0c3ac81f70bcd05ce02281150bb61ee463d40ed9966066c2318c43185a2ec2022c2c3153e01141978a9d0f1e03b454f80450a9a3bc417e40ed879603b40b9868e865f0e9c2ec86a11de101161d382c3153e03b4035834303ee0cbc54f82c301da01ac1a183a703ee01141c7c5e715410cbe2e8838e808b05dc3f28701082610bc391846710a6193c02242c3953e1adc30a8a9d0d260b0c29b8a9f0c2a2a742b287e512c212e4161844107761dac197453787963cac2ce853715211a3e1d383430b3e03961cc80b101c9185616180a30c2a2aa451f8639913e0eea30ac2c30c03028c2cf454d88821adc2a682fd87ce05dc17e454d9552295c51a817708321dac36c84a110f90e1e55480b10b32167425083868a6f2a7c1c7cf2b071d0e1e4fb8bb285872a7c4898ef1058601ac1c385d10d410e1e54f8ef100d62fc2161c91d153e244c5508ef10fca) (ReplayFast.packedGroup 6 0x9c32b86a2841702bc105887f0b3d082e01a8a9d0a1a258407a82f1014e129405d82af041505b654e89610a1a2a7c2b2815f07ce11d458b82e70ea608da0b0ca9d12c22a942868cb71a36058458f8edd0f8605b20d0c343154a0684508875b0eba03240538035153a27ac2408d1b11ce169c3ed83f50549068655286d901920f9c4f5803501ea07c43ad875d098239a434040c9830a00d454f80a51539029e01a80a7030a2a7c54e852112c20302053c03501762a7405380c90342082e2cb8226834306843b18035153a140407a8a8e834300d454e850101ea11cc0d08035153a140407a81050be213120d0c03512c22a7207ac0350f262a7205dc0af068600d4032840912c6167c03c83a70af62a742c4817d0f2609fc1c58427011214ec176802b0342199431e4035954e20e454f8aa502be0d0c01a81f108fe05f405d8e0107ce3c6c15683a10cc612e424383af050d00d61d381f101763c6c156817d1c0200d4550834307360f1407a820b0f7601e41ea420b87ce11dc1a58487070d00d6552834303e209fc05d83ab0e020e6c0be88391e3600dc21781a700961c1454f80f502221b8429d815f006a082c3dd8ed8845f29c44f88a5b086504ce0998aa884232aa43d1862c8267295c3214007885e1e92001c2970422000c032807904fe1dfc057878d0d9a295c2b3837b0fea258c54e856504d61bbc3b385990555000e55382110006001c05884a0800f1b34001889f14ae08441828a9d051e0e9c3c6801f001a0e4416c80ad12c6159444d889d06fa030441e84ff14c208bc5388a6d1426192c3108aa50e26197409980070a52080465a80e598f63c22001ca570d9a08440728305153a0a3c03c878d000602b414e845d028e159428a429d800602c452b86cd04220c1454e83a70f1a0a5c14e400384220eec52b86cd04220c1454e8565051e0e9c3c68297068a0d045278393010a258c1338aa504d6235c0018cac860b1a842eb80a3084a227c168c0b3154903964fd821105a20c141a183a70f1a167c28580e4860b08441688343074e1e3414b8a57154a130c1db859f153a02c4273829d8aca0a72168c21105a20e9c2ec8a9d0aca295c377896305b2227c24a8aa485a32a9452b84950986139a108c9fb05a201e453a8a570d9a3b7c147814b0b220842146ca570c960a3431042d194ea1b3452b806503c216ec259887b1142228c26986f514c2187a12fc28f02960846108825f0e950a761cc8dbf12c609aa146c14d09ad0a0e34983a707261284263425380ca07b4254421d9bae087210fc5c101ad059e0b385248017002c124871d19f600ea06bc03101ad08766e0899f0505068e01c828f0346162a0f9c28f154200dc217849f006a044a06ec0a3074e037205fc3a703e501f604b80bf00f907f605c84a683f7021c1c4860103c3078473a8a9d0d42078454f878d0d6e021c4008957132e1f9429341e183c22a9a0c6c9eb1a3606320f0c087154a01140f08a9d0f26168440082590ac227ac33b87e50cda3b1209cc57d051e01e4244813883c31a844ab80871002028c24b862b13d61f940f08aa50a5a174c5618a250c8e34a438f839e83c3168c5528676827332c40a4821d027106364008957097606320d1caf10345070654e85011a1a2a3a043c08703822aa444f8f368383021c1a140b786d62a9a043c087033a2a8405b8aa5010e06745508701008a021c21c419d9cea2a72075c065008a330c6598c410d961df469d80ea826319b42a04087810e2a9a075cd1106bd021e0758087154200dc270886f059e0034182846e810f021c54e80eb154200dc4378323154a14b409886c10c1504c655080eb006e21bc21781c1154203ac01b886f00ca021c54e87931d1a2aa40ce81fb14de25944ad85a106462a942968f0b1dae04c4128860a82630a4c0228a9d0f262a8401b886f0646138416782d3154a10bc1dc8a4f08de197425789ed051604c40f085290ad61f743fe88cb189d07ee0328aa101d6021c54e803710de10bc11081c18cde0c2420e419d81d62a8401b886f06123c22043caa101d6138401b886f07723a346c782cf1552011c0fe8423010e1994527831f063a0a6401b875118ea11145cd835906c6094a075caa7154206740fd8701065a02c41dc839912c603ac55480ad01522e1a075ca9d0a1a1e4c33089eb14e229b40758aa512ea14a40e041fb833a24740ce8a7512ae1f9402289eb10a6143c5548613010e028c55081ab1e520b3c197419d954e2a8403281fb1552087c0ce870d0659094e129828d05a1087e0fd8aa50a5a087c36081ab05a6186a10fcaa915420ee401b81ab000a10bc1678065008a14b430984971816028c0438385149e13c428e821f079d07ee14e81fb0d862a944ba8a351d0507ee0328aa1033a0fcc0fd429d8d8638b455241fb95421f1c16781aa81d72a8453a832d015203aa0cec32d1d9e344c0ce40eb83560b3c0b740cf953a14044248a8f0c1e1c62042c3a709163294015820307262a7428789630aca0bc45ba84cf0109026655081ab006e0b42042c597060d020e44a84f1172d01960fd8aa700ca297404c82970e2e1adc3a580830086021454e82330bd200140678aa88133019404c8aa90d42026455481fb154e019454e8e750f620f7c74f4099813207ec55380af00ca27ec3fa8aa508b62b6c2f481d88133)) (q (ReplayFast.packedGroup 6 0xfe554848900f20a3c63a8053015200fa081c52f0ede040c6134075874e0a3c05180790232196403a83290cb608ca019c0f5155202140bb803302aa05641f3841315421bdc0b08115094e15c42488b9702b2045425382b50146104c55083e71e0211041478937126a0c3403c8d3f09120374275825d09260a9c3bc8429057505865548a9f153a256c3c7856516220d0c24481eb0585055604281d8806702c42d08595153a00cc07a8aa91e8500ce01985a30b4a28a40428a9f14ba168454e81150b2a247c48680b101ea2aa41478177047e099c32784a70fca33fc4dc89ed1aea055452e891f121a24543e687af144a2eec07f4155817e01e41d385f905a60552019c28f02ee2a84002842f075600dc27a803306521774119415585d220b207ac0f50b4a168c0428a9f03fe1b3432040f5954a01140428a9f112a29d407a8155153a3bc403c86cd14ae0a3c1a184890f762e5c06e84eb04be08220aaca75010a2a7c5528ef10d9a00d452b82ef0d0e19f207ac085153e1b3452b8155153a1e844ad878f01e90556550842f075600dc002828f02ee028c0888329035e052c1228078810b2a9404281eb03d22f3a042caa502ee041c2f28155008a34fc1d38079154a374c14785bf01e20d0c35184890a8a021479c802b015a038c040840882ab011414783a700f21f94552895702ee0d0c34084890d1a09ec1ee8155015202b43328085196e22541eb415580620e9c03c828f058204640a7c42701c5041e3f28aa9179e225440f86d50dae145c3798385035503c650c8a75103e3a6a06dc28f02ee2a8406d814b0349036e5508005090502ee06d8aa8810b01141478aa900ba31d433281fc80bb2aa4036834f0152019c10b822d08f1016e553817d00ba3754039814f006a2aa405781d719ae33540ee8b0d04fe01941d38d3f00b612841bd85c508562a74559833b091a14641298a9f14ae021202dcaa500ba00d455480af020e2a8422583a7154e01746ea8073015e019402d8cd5153e078c41c8247153a1d9c0cc80bb0b0205ca02ecaa700ba00d455480af19ae335435781dd0d6a016c0be81551e3629b453880f110720aa454e848d091e09e415c87c102c2147c525855b113e1bfa0b0c05d091a016c0be815519ae33540ee80f1029e02bc78d82a9091e09e41d3807910721d9c13f83ad12c602041ad83f681e3053c01a8aa9015e03c20aac14f006a2aa405781e301e30eec44f80f080bb2a9402e80351552016c5538155029e34fc0be83a700f202bc66b8cd503ba09fc03281e306ba164415487d9033209e407180810acd055654f8155142603c20aac05b015e1d7c01a8aa914ae0832078c14f00b62a7c3c680351552295c3af859312c62c2202ec28b03a600d455480af04fe01e412983a70272117401580e3029e0dc40bd80af04fe164c10189630a1e03c454e833b00b9053e02d8160820f041c553412988b21f52083c05b02c205f421787a50be602bc0a7805b015e084c4b183ab006e05f413f81070a1e02bc1098963006e0eac13f878d00f211c429d80f116e9041e54f883906ba2a743b38107025202ec0398dd4829f3ca422e41298c1217ec38c405b80b6078c54f8651006a2aa452b81eb025201e4552897510f60e9c09c89eb074a276a02dc035155204a403c806504fa2a940a786fd074e166c09c805a829f2aa43168895081904e62cd806306d104a601a8aa7154a0d1c09c8aa912ea08445298cc7074e2f1c0a78128827307c409c8aa8829f05f403c827d015e20e422e82750eba2a7401588ab01761604083405b80b6074a09cc1eb03c6118405940db912a18b2066c011002a29d4554866514e629bc0a780cd03d204e2066c011002a2aa43328f09154a033421f81d8819b2aa41a68957002200545548665177210bc5288aa5006e3c244f682690ae2297c3ea887f019a004400a8aa90cca3c244f6857114be255c43f83ab02ca004400a8aa90cca3c244f6842f14a22ee440082e5014615c452f83c1154a0a3c134829702aa036c24c8491087a0bf454f8b1d0f1a309c5924165929e0592066c16d0756229c0668499093a1f9467f8cfd0df1033643f8957153e1e340988c27164a0ec4282818f0d3a033437f418f8f1a158c138869882db297c554816591d60eca0aac011002a2aa43328017094e200443f8f0913da1f942b88a5f19fe25520a7c011002a29d455486651e12005c13489ff19622a9452f81eb15f6053c2ea81a102d9053e1348a7500220054554866502c23c245508a5f031e2a7c4f68a7314de10c44eb8a0d14a21e345938f0b02da253c4ab855d04aa2c24393814f0c5e05940aa890307c9063e54f834913da005c3c6815f1b4e10042b482d304162a7c3c68aa11002255c5398a6f0aba2c2412a8903031d082e4a78b25096e2c5a0d0ceb714c105b64f68a9f0f1a2c9c21f886d0a263adc3288b650aba0d920b0ca75006a2aa207aca9f112a159413640c993da119a05dc27f015e139406c405d8ab613ea01acaa700ca07c413f80af017600d41a18489074e1a8c03c87a9044e02fc02e8454814f2a7c52e84cb0e6100d65528343006a07c407a80a7034205b4105826b07da07c40648aa5068600d407a80a7034205b4105826b02fa0582135c6d907ce1342105c035153a029c05d806503e209fc057820b0ab608dc14d83a700f2) (ReplayFast.packedGroup 6 0x86a046c07900ca0d7428c8b8480f72aa40148a9d0b4229d43f586d5010604240f5822100720e9c0378a9f154a10244b187470c76009c17481a905aa0dd414489f717ae1bf446a884280df2aa453a86cd14ae0b42031c6cd00a7157c27f4029810602240518063155200d40f0828f00a6018c0148f5c80a70e9c1a1870f05321024244807900e201d41b68a9f0ac6015c3328c75045627fc0f5805304d22a9404b8e0302be032406e405782fe00ac0378202805301ec0318aa903c2020c04480a300ce023433280290406023c37e828f00ae2a940318aa9011a0f9c0af4057953e07a477d8aa1000a015c027408d80c62aa404180890146019c552808f0dfa0fb46e782bf05d62a7c0468063155207d403d80a304d2199c39c82030a1e32dc796408d896e00cc54f878d00c62aa403d8aa50f9a00d404e8033153e1e340318aa903ea01ec01a80a30c9a3c9c05a8091011a023c55287cd0146243448f8595012902d63b48913123a03340298f090e72080c4f6850f0a85027627887691216247406680531e123b74579824113da03fc04e864480f7023c55287cd0dfa018c55480350146020c044866f02fe35440338a4f0cca09a40668dcf05d62a7c3c6807b09663074486891f0b4613c4326809594521edc4c986590ea9023e55280631552023c06680830112028c05b8067149e00e4485891d012a02d40298665150102de0318f5c816b3bec10140958f9a01e414780a31542001421783ab006e17dc39f8111114e0c841228297012a1c6c4f586e4812b011c2ef408f80c62aa414780a3012a2a8400283ab011e046c08e8209016a018c55483c107ce02dc2018102816b0784147815f153e01e40f4867e812b025449587cd0072020c7a080b500c62aa435040b5892e255c4f587e508f620042d6823f10ba29840ab8861046e129409188ba812b018c55487cd010602d404181090d92025205aca9f016a018c0f58b30816b1a8408481eb0c3627ac3f2814119fe1a0204ac7cd00c62aa430d86a0811f2a840d580370169018e03180f11549018e53a80a301060e9c047803503c20d0c05f8075051e01e424482d3153e04641b686cd0ac612cc031809513ee2a9204aca9f0d9a29d4259878d16da0254335828d1c0617d2047c107154900e644a808f03d62aa401c8b111d3d00e644c803903c22a7c43f8074811f00e4041810b112a2aa40f08035113221fc449807514c22a7c3c687028073225401c8a9d0f26246448d8aa9006a27bc25e8c0a80732a743c9891b121e22640f588951552078401c82670d922a7c02e40399816020c0858895155200d40f58a9d0f26246448b891b121e226404782410cda141c1ba876d0be200e42e08aa9074e12241988c7480bb0a3c5548a9d09122a04068805d07e217c463a8a4f07461b72073c14d0aa503660a58590816b0d9c071408381062aa444a852281070364073817f154a020c05a805301e902d606c80e7006a02d403d8083154a03da05ac0d90b4a297405a85e1184d02d62d08a9d01ce354406c80b51ea2192c2f084f081072a94073817f0cde03643c6803514ea1b3421684350a622a7403c873f01062a82073caa501b2039c0af842f1739039e0738259014603643c6803515420d0c24486a10812258c0af83e71eaa32dc53185e1162e253c58488970595040e1df857081cf039c06c80f783d603d60af8b1081cf0e9c12c8aa501ce1eec03c828f05ae00ac041c0a3112a036452b86cd051e0d0c350840912c6057c26781c70105039e051828f15420eac01b811100f2046404c40e182fe02b410140d9953e07a434080d91132154206cc259016a2a7a068c1e9051e0e9c5408489007e017433240c9887a3c2205ac1e100ea21fc2a8407581460a3c03a83a70fa5020e54f8a570bc2225437f878d045e29d44678b17099a2c240b5864b09e2020c4a784bb046e249c499830d13ca2c843428679156a059c3ba40a781c6180c06c408586520a3c0bb81ad051e05dc163868280eb0e9c346406d874e00fe056802b051e01e4390837080672a9401f8085153e03d45548033122601d40648053123a2484485891902ee1794066806d1552297402287e500f21c3c05a822a80db2a743d687a10ba21e3c2de850f00da17ec2de8aa902ee179452e83030e162a04324841d0db227b45f1406d817e01b4022870f074e01e4147803706aa04a421d83a30e4101b654082d3105a1b646ba89ed16f500fe0428a9f01ea2aa4019891300ea014c48c80f7008a03d4019803f0f9a021454f8aa9122601d40298a5d123a242c48c828f02ee179406685c915021b641f986650746094403684ef014e27b422487e50f5e039a053cd75105a038408f8a9d0ba2034405340f78f5a2aa43f280c914ba01e454080b50cc903260bb84a70e1203dc30884190ca6032203ac085153e045419f833c807f2aa41478079074e0d0c1b880d7007e014e0668666806703d45548035010a2a7c022828f0066226443f8897121e246c4498079074e014c07a803310fe245c4828899008a2aa408a89ff14be0e9c14780a300f2046405f848906da018c1698d3f0fca01d45dd836f06c2095c3514075874e0a3c0518079023205dc03a8431058e08cc2fa828b18e628941fd4053953a1eb42e8878f0206170406b8371155200d44ff8a5f007e07ac08781270cf9))) (q (q (ReplayFast.packedGroup 6 0x4c60ba81308273273409c413d800e02b42cf4095801a0d0c244800f012904c64e68130827315d408340b985221c24253804d01722a7a09acf2b0c0104c629b8106825b05e40f9410384c22aa2004c00902061012083c009020e0bea04fc1e304f1015e04f805682171e44085412980f204e4554405f8912017c554404b84fe012a091c0651e5d047e0438b4d1551037e13f853a806b00d406f407180e20af208ec06507c102f60f780bc8237019428c400b80160e0206ac0a301622a62004c00901a904461a086e8821f258c4898392801315e40048e7880a70024029403f807e2aa2085c22f1551000e0018aa88213295c554410780120e72081c00903a103fe1398aa881ef109455440f584c62aa2078c24f1551004e0098aa881df2b0455440e98012064a073c9fb1551038e2748aa881bf2f1c55440dd8c7e2aa2069c2ef155103461b48aa8819f1fd455440cd8f462aa2065c0090f2903262f78aa8817f1e0455440bb8e522aa205bc12d155102d62888aa8813b166c5544097993e2aa204ac00918e9023e28d8aa8811b00244ff408585fe2aa2041c0090ae102061598aa880f71524554407591362aa2038c981155101be5188aa880cf28d4554406394da2aa202ecb491551015636a8aa880a72aa402683511502003c3324009954e01540298a9d00122a7c3c786cd14ae00d42b289611e5614ac2848a1704e61da202ac053153a02c43bb4053800e180201fc1f9195900ce08e83b48013001c3008009000e0d0c0078033074e07dc118808900a619941cf8a5300f212240f48aa51466220c54e804d007e0f8c45488ed06e60154387869b15d60e8c073822304520b3413d8d6880ab001c2cf4053815201c2004c1fb0066021c26c80451106101c55280090d860d0c1d3800712ea07fc3508399153a258c5298cf104020f8c0b8879314da35bc1d48a610fc614a459d4039953a1e4c529855b027a327c37782a080670d0c1d38aa512ea00cc022817700ea1a6c0f4848900f202fc1478a9d05120db46fe82d304f600740e58031010a069c5038a01086213a44e48637007d00ce0038343001e0e9c55280530d4200341cc80390cca258c01940538286014c1a181fb00e9014e54e84c9007219b45a9403f8fca183201cc407154a07fc074400f801e00443e84033953a14346898b1f10ea2a82017c517155100a6015827f074e14ec077869f007e2a72003c02f154a2f3c014800715420eac6c78087000a00bc01c8aa914ea2a940ed8a9f03d6085437e80ba805300bc55489fb007200bc5548a7500662a945e781eb00aa020c0178007006600a454e85a1155229d45528bcf021202bc029843f0ab63d04529846b04ca298410082a280ab3c241c68adf155202ec108879f06d100ce552802f155225d403c8029153a020c1d386a908d619b4047400780ba001c55081ab085e00dc030803301520e8c52783108067001c1478aa1006e0eac0148a9d0f26168430280330c06038c03c4033800e0a3c55083ab006e01740d5806109de015452781f2800f001c01484fc800f27ac0198029153a14343c981630cde019c0148a9d005e2aa401c82b70066200417a881912ba1e4c2d081910262017404180070ed6018a003c03300522a743c985a1051e00bc554803903222574098850d02c619ac23e837114ea017436c8baf153e001c22e8aa5061636ea033caa1085e00dc236811280c71584677405d80522a740418561006600a454e87930b4206444ae8d6f026200bc5548a7500ba35bc0148a9d006614343c981630cd629846c384de80bb1a2c550805d1012348c373405d953a14344ae82f510a606d408640538daa12f2017c029153a00cc0d98aa5005d013e6b783a8805f00bc0f58053009d01060bf804080a700cc0148a9d0106156c01781091e822984286818c809f00a454e80830aca2a7c0f0828f154200141d58d8f1d1500be0f0828f00522a743c985a1010600bc36c83f107e60e8c029866f0ac229842ad8a791e8207a455081ab000a10bc1d58037019e0b4c24f80d31b1e289445c86fd009d014e0178029153a1e4c01a85a10ed2244c17c81e114f207a476381e907e62a743c9846900b900be0148a9d006a1e4c041802f153a19ac3368d1308d62a82017c2f914f207a4540400780522a7401c808301120e9c03c809500f20e9c0148a9d0072020c044800700522a742d08083011200d40f080670e1e1224332822b04d20334552802f00a61f340f08035006600a454e87930b4200e40418a3300c62a7c34d80cb01ce35bc74d866d0381014e63a8dcf03d6014c54f402f8106022403381e10e1e08ac06682690cca122401a840912c601e41d38029153a168401c87bd154200bc0318a9f0d1a1a6c09a8027029a39dc3948746805f31d46e781eb153e158c27f4007955229d403786d9175e2a7c17b8aa50ada00bc01480830cde001c336866b08d62a72003caa10356001c255402f811e00ba037c409010201e469f8029153a00e4041806f153e2a9404b842f15e210a4550808d00f619ac336846a812f00a454e85a100f21024528809700f6348204bc9631542109c19b409581c6037c01b8aa1012a0784033870f0456033426a409580522a7449a8039056e2aa2047c5610d5208fc31d841705a900be55081ab000a10bc01b82cf160a1ba4115802f0292) (ReplayFast.packedGroup 6 0xb2200cc009154e09fc55080b9089a04bc0c48019003a008404c4019954e002455080b9089a04bc0c480a10ace0f341dc8327050201e413f8a9f0412091406f802d07b609dc552827502be040463d840300ee2aca009c00902e2059c206400b820e1282004c00b153e02e403583a7007e01e43c6801b00262a8440187ff16ae0a3c553800902c60e44011817104ce00645078bbf011e158c60380ef02d2026c07a85c70b7221140b586710a49008e1d383930916015c7104013953e2a9c05c807d00262a7c05c806b075600fc5528aa7085e01f401b8009021205dc0738bbb0dc6044c4f6803d036e06441aa80230d89004e029826900260e8c0b78ef280a72a7c03583ab007e2a94553842f00fa006c00481630f1a014c53081a1173a05fc22e80b90756160c38080b1050a02d2035caa5153e058c08480b30012006c0d881651c0500fe08780d480372a7c552803f154e01f400d8aa7085e02e4051815f173a05fc2454053953e2a94128808b00a6028c05c815f002205ba01fca9f154a00240b18aa1027e2c7401f80930b1a042c0b28c07003218bc2e585c7026100fe5508aa5032600fa029c009012201ac54e403f953e1e345508aa50012058c0848a0f14c2192c06e8f27007e113c2e685af02d500fe2d985cf0ee5006654f878d02c6042446785630105002600580090172159a004c49b0012330c55380190ed6176a00cc00919862a9c01f896300322a9454f878d02c604240a9865113d63c9c29a85e6807f2a8406d80730e7d006654f801b014603dc00c401b82b62a7200ccaa502c602e408480b302e2175a004c009001702c40518a99153d002600480310ea900260048d3b19660bcc61684630db6045c6a38d0f001623fc3c1807b0186266c67d80b91ca22a9474880191c2a0cdc6e08b9501f605d400d8dd7049a2d7c232854700a638a405c8e511c2a34ec0d980cb0255006e05c8a9f02c6042407b8a9d0f1e15941414019953e058c00bc1731549002655280b901e20e9c70a8d3b19660bcc61684630db6045c6a38d0f001623fc3c1807b0186266c67d8ab1051e394454f8163021202cc0b8803f153a310c20580a30b6e161c00c85d71c522a846e086551bae153c04a87ed0036023400b8e310a8e37840e9820508ae0c044e783cb07fe002201fca9f0f1e058c08480b302e201e405c83a7051e059403a80d30aca00fc07f81270b3a04cc0518f2a82670e544b185ec807f2a7c0848163016601d43c7803f0ed103c654f8163154a05540d240c399f632cc2318d3b0186073c242407b818a02e454f81630212067405185d701ee05c40598aa4802f058c08480b302e204a40a981328023004400b848a80a325842b280f100f61424028415b953e03c454f803f153101ae54f878f02c604244b0815b0aca01ac07a4131888e2a82060ce29032e03040984001800212a20e1c22b030100e600380391551070600384b4836b001c12541b3800e09ba01fc007007d038e00380e28217001c0854003800e000a099c007026504a6003812880ff001c03f41af800e0842084c007021106b6003821c8207001c081415d800e057209fc007027d02ce00380b281ff001c07f41ab800e07520d4c0070b7d04ee003813b155103de00380f681eb001c07a40f1800e03c20d3c00704b5004e0038012834b001c18b41a1800e103c554419f800e08f2077c00701dd06660038a3e832b001c1de4193800e08e20c1c0070305039e00380e681bb001c06e40d3800e034a068c00701a10646003820e819f001c067418f800e1d120c6c0070e85033600380cc80e3001c03840c9800e032205fc007017d05ee0038e8282f3001c2d540bb800e02ea05bc007016d02d600380b4813b001c04e4173800e2dba04bc007012d023e003808e82e3001c77e4085800e0212040c007010101ee003807a82db001c0f3402f800e00ba0b5c00703bd01d6003807482cf001c0e14165800e067a0b1c00704690586003819482b3001c29e4157800e07120a9c00702a501be003806e82ab001c2ab4067800e019a0a0c00710f904f6003887a80c7001c0314125800e049202ec00700b9041e0038b6315510156003805481d3001c37640cb8aee2aea02dccfb153e3444311805a812b32e41588abb172a15dc6a5408d9bae2a846e087ed16be0302029ce4b1efe14cc0834051953a32b4795401b99f60fbc0288b5f00360fe2007c9eb153a25843c9850d099232b458f84c0800f2a9c0038343074e36fc54e8343001e023452f8053012a27ac2648a9f0ca20b6c79a82690fc2032c0748410827302c42c4873e8107020c54f41359d22151c29f8ea3154a3a4432a8138818b2a9404380c50711031e6a483131e11031605c81fb0146021c1d389eb155628fc0ea8a9d1dfa142c6cf8394818324fc1bc40b9800e2a9a054c1f70c0d029654f8d110829016e558805a813716c42e140838f1a026a02dcd4b1c1a34ec02d8c4880fb0a3c0a484f680a7001c3008dd300fa0e9c3f281c9026a001c54e813d01720b644b1828f072202a405880c5018e19940418a5f02862a7c0528053018207ac57c815b02a901f60038a9d027a02e416c807d014a050203ec3a700f2122469f808d00fa0db20aac4b106d9050e121865e826b001c54e81410a1a04d20a0ca9f012b07a404a4135953a1e3c09a8aff07b1)) (q (ReplayFast.packedGroup 6 0x13740198d3b154a0c942288d47001e016c03380eb0056001c20d402b82ba048c616400f80322a940d48e15038200544cd8cb9026a2bb45ca8dc3032627ac734800e803b02e4004802d154a01340738aa7003a00440198793061600d41d1802b00120e8c552805700f20e9c2ce858902720dc4550822b0dd2117403487e7046604a40bd8193005d00ae3b4802703d600aa016c009154a01340738057003a00441d38aa7006619ac336816d061600b42cc85890eae011c1b88357038500b60048aa7154a00d400880330f26009c37480b900122a9c552801d061600441d180330f2600d4013802b85ba258c115873501122a5a013c0e100da0f4a00ec0090022039c1d38aa700661e4c55281a9038201fc02b81a700f20074335866d14c2060c03887e3006a1bf40ab806f03d61d5c59d818109c6270c4e489c704560b141e980e0803b0024552804d01ce015c67d86730c4607040198d3b004e16240158c2d1a221b3c19987851a8e1144052899b003a00f462080330b1230b42ce8aa5038219547518d3b1d220154017816d0fc62cec4e481bf07de36041fe81030059009e00a8aa5154e00d40da401d80e2016439240118172004402680150682175c0738053004e09a40198793154a07040d38a61010a01640da40118172039c029802700f22a9c1a085d704d20e9c01980150f262a94031812500ba004416c80b1051e258c0e0801d154a02c400a816514c206d200ec1411aee1bf4068801d05a601840a680bb008a14a407184310da229441d4402781720d042eb826900661e4c552852d195a017c031812505b2258c0cc81ab008a009a02fc0571549009e01386ee80b30a4c03c873d195a017c05d814d0039015e074806702f5014e55383e9087e3c22026caa7009302e400480af002201242e283a7085601e413f811b1a7e374404f4049817210341a28188808b07042ad80390dde025c0174015954e039c05c8009008a34fc0bb8449154a0e9c0198049051e005403181250bb200346ba841d1ba63c2463d81a9038200040bc817100160f1c3da861d0f1202c42468663039a050c09b804b8ad61e4c2ad80278a521f5a000caa5074e1bf4000845d04560184068401581720024022817708922a9403c83a700920a3c00a817b0dfa05542c88149029611741e38129013a034401380090066162400a8185038201c40d384fe804f012c552803500f20e9c019828f01ae009c3c980b10aaa1a24547404b851208cc374804b009a0ddc03086630841005600481850bc637040228aa5006a05dc2248aa100f200cc024828f03d6058c0b08055017e01440298269005e00540048019008a2a940d48e1504d232b455d81851a7633ec62084dd00761b3c6a3879314c23c0c04285c1185a015c0048045154a06a470a8abb030a34ec26e8cfb007609244b686cf1a8e32347148cb880af04d43c280a5172a388a00ac009068200541478c7b05c60b8420f82d3042a086c37e818680a7014c05c8049154a07ac1d38075035e1174399405381720024022802f006601546568049154a0614028828f03d61f640b080351a7e05dc22485e3154201e41d3879314c23c0c28380c90b82014c0a481af04362b5c0b8815904860f1c02c815100ae0f0c1bf405788920c6427681b90345014e00480b900f20e9c22e822b07460c6c044813280a302e400481eb006a01e41d38033051e00c4028826900ea06bc22e822b0746081c1cb831b014e16244b1830e80a301540b08cad005e2984781821f0191013607680088097002403c83a70946044433a403d954a2a9c01e8034808f0cd40c740358172002402385d7068a0d040b886e9006900f605180f6806b06bc39c403381722a741e480a30acd00b600c8aa11b861fdc11d80c0803b163c004401b8036007400b80d4804302e403e82cf0f8d005e552802b001604240b18aa502a6008400b402b8212058c0a98021153a04f40d3819500e21bf400481630b22053453080b70a95008605c80a30bae03dc6bd401d954a0074004828f00f22a9c3dc80290616057a00ec01d004100a605c80a300220e9c11580570acd008e659819a803b19ac00e8aa48043014454e401d801202e400e89eb0ca2054c553810902be276c3f280d5144a1414352830b020a04843d58855022a258c16e401d93d619440a9810901e5006e00481e30212006c337835d02c61d94112807900be047200dc009154e006c0c287ca8037002441c8a9c803302e472840138156062a004c013153e002400bc04d1539002600b8aa1153e19443f289eb001202e4050801302122a943c6837b0c56054c09d86be802f2a9c00b800902fa012a00bcaa70032002401a8016803302e40098a9f02122a940b180b3001210341a0801b041201e41d380df003200ac1ed4019953e002455380a1081a0d141a0818904fe2a940af8019032609d43b3801c8037006c0098a9f031a2a9200dc01900362a945538009014209fc54f80b90ece064c0af802102fa0022010c275003b00741f582670012028413f8275055a0a7c54f878d00ca01e414a84e308a6123432984b9011e283c019401d80120284008807912e2007401480e0803b01e422e822b075a040405e401b801201e4553827f003602e41d3805705bd006e552800907b6028400881ed03d601e41668aa7074e117402c812909e6) (ReplayFast.packedGroup 5 0x300040018a9d0a1a25841c78003153a25840028079074e0a3c01b80070e7d000e004800303ca2a9c0054003954e002c0008267154e000c1d38aa500fa06bc0078aa0800f04e40a74005800200140518388800b2a9c55083a7000a01f4553400587460b3c1c14003800e0014286879300060a3c0088013037602e4006807d154a0e9c01381b508ba08ac63d802105b2031c1c1401380022a84555800480230004002807902723932002ca9d0007000c0048001014601e41d3805d051e002c08c8aa504ce07940a480cd0436054c0e080050282003e0b880a902d9001e0048003000e000400c800f00f20e9c70a8765196634ec14782f3154a00ec0088a9d1886028c0058119004638a418581e5029201f40a38abb16520864751815f048e30946a380a50359004605c800113d61434552828f0ec22cfc336866b00f2067c4b08aab0fca07040408aa110aa03e400681bd00fa00a4086400f954a01740b9400b80120a3c03c87b90051001e67d8003818a000605c8017077602c405c8009001e000c02180170c3a000405c8009154e003c024805d0006010c3c9828f00f20e9c2ec866d0b3a3c0c10f877280030034009800b154a054c0e0820100ba001c1d385d9002209ec00a866b02da00e40bc8237000235bc6dd40158172002400183a7000e0a3c03c8043002a2a9c3c9800f009201743b9821f001a004c0058aa502a60704100812500c61764008804b0ad605e42ad8001009d005e00481c1154a054c008817108ba04440668178800f002405c83a70bb20034001804304f62a9404387930026054c0cc81c1035605c410085070b3a18743308007023d004e0088aa7087e0392008caa7000602b4020400f801202e400780af154e033c001801303c62a940d7848a801f00240018043002202c43c9828f01462b7c0568aa7154a01e40288823043e003a008c009007a0e9c03c800300861e4c018828f0eaa029c2c4800f8a1a2a3a005caa700062a841d58d8e800702e4004801d1c520e9c2ec804d00ba039c552800300160eec00780b9074e2a9c0018393001a004452780fd04560c54070400f801e066471e8abb06a60362007c00f002d000e05c8aa7003a00340088a4f1c520e9c2ec804d00ba039c019879301620e8c13380fd003607040588cb3074e2a9c0198aa5052e007c7878003028a04b410086d300561c146e0402b8032002400a8cc318821d24365850309b6186426e8d3b08a20f444cd8d11154a06a470a80330f260cac5ca813508ca2bb4221882f08be2124616401b9576003c00d803f0089003e0e08c41002a330c65986cb0e92))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 18, ReplayFast.get4 done.1 0] = [0x48000808000080090000000000004000010086004000020200010000000, 0x48000808000080090000000000004000010086004000020200020000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x48000808000080090000000000004000010086004000020200010000000, 0x48000808000080090000000000004000010086004000020200020000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 18
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48000808000080090000000000004000010086004000020200010000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x48000808000080090000000000004000010086004000020200010000000 (by simp)
  refine peel_all [28, 45, 53, 74, 85, 86, 91, 100, 122, 172, 175, 187, 207, 215, 231, 234] 0x48000808000080090000000000004000010086004000020200010000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j13.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48000808000080090000000000004000010086004000020200020000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x48000808000080090000000000004000010086004000020200020000000 (by simp)
  refine peel_all [29, 45, 53, 74, 85, 86, 91, 100, 122, 172, 175, 187, 207, 215, 231, 234] 0x48000808000080090000000000004000010086004000020200020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j13.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 (by simp only [e0, iff_true, iff_false])
