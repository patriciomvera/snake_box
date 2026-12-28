import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d232463889)) (.fork (leaf 0xee1bc33827) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17e2844f897) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c237c6789f)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822c456891) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021c437831) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2102202402803004)) (.fork (leaf 0x1762b45588b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x11e80c)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xda1ac3282d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15a2744888d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb215429845) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1ee2dc59837) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1d432835) (leaf 0x131832))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xea1941a825)) (.fork (leaf 0x1de2c45788f) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x2023c4778d1)) (.fork (leaf 0x1762744d893) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe619431843) (leaf 0xd0d9a244)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1be344678cb)) (.fork (leaf 0x1d21a433829) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1822844f899) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e6394718c3)) (.fork (leaf 0x15224444809) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd212423809) (leaf 0xde13c1780f)) (.fork (leaf 0x1622b45282d) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13e84c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x120810)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ae35469893)) (.fork (leaf 0xe21bc3382f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023fc778bf)) (.fork (leaf 0x1722a453889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1de3b4758cb)) (.fork (leaf 0x12223c46889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb8d6a236)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021e43b869) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xde19c27847)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd7da8248)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21a433865) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x20220430841) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e61dc39863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x14620c11803)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ae2644b893) (leaf 0x12de54278))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11f80e)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c234467891)) (.fork (leaf 0xfa1b43284d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1ca2b452825) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f23a4728c9)) (.fork (leaf 0x19e27c4788b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb4d62234)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1dc39867) (leaf 0x10760740c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee3d479873)) (.fork (leaf 0x17627c4d88b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xd45a1246)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 10 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d61bc35863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1ee35c5b877)) (.fork (leaf 0x15629451883) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x15623c45883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xea1cc32855) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1e23bc758af)) (.fork (leaf 0x1b22844c889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x121892)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x5b036)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1de3ac718cb)) (.fork (leaf 0x340580a012223846010) (leaf 0x126645274))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xbdd742e6)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xd219c32863)) (.fork (leaf 0x1622bc54831) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e634c59873)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xdbdb035e)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b234464889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021fc3b85f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e22c456831) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba35462855)) (.fork (leaf 0x1021c434831) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc357f2fc)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21b43284d) (leaf 0x12a824))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fe3ec798db)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15e27c4888f) (leaf 0x138840))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xb2d5e2ba)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c23646b859)) (.fork (leaf 0x1ea1d432835) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x620bc1682b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xd259d338)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 0 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 9 6 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1a233c4784f)) (.fork (leaf 0xda1ac3182b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1422744c821) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e63ac71863)) (.fork (leaf 0x1922a444809) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1e62ec59893) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ae34c63897)) (.fork (leaf 0xf21d439835) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb214424809) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1b22644b889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x10c15f) (leaf 0xcad8e240)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1e6354698c3)) (.fork (leaf 0x1de1bc35867) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xc611421803) (leaf 0x7)) (.fork (leaf 0x1d22a452889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63b4758cb)) (.fork (leaf 0x14224446889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xbbd702de)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f636c6985b)) (.fork (leaf 0x1021e42c839) (leaf 0x1338b6))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xba16c2a853)) (.fork (leaf 0x1e22c4578ad) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1ba2844e895) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd9dac248)) (leaf 0x10e1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 11 7 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d636c658c3)) (.fork (leaf 0x1d21a433865) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x14227c4e891) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14624c41803) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1622bc568ab)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x15222414809)) (.fork (leaf 0x17a2b4558a5) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16e27c4b893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xc758723e)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1b42682d) (leaf 0x12b826))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2023f4768dd)) (.fork (leaf 0x16e2bc538a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1d239454869)) (.fork (leaf 0x15e27c4780f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb6d66234)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23646a899)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10960b414))) (.fork (.fork (leaf 0xda17426845) (leaf 0x20230440841)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xd5da4346)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 10 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1c62cc51883) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da39462865)) (.fork (leaf 0x13a2444688b) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1f63cc6d8d3)) (.fork (leaf 0x17e2dc598a7) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ea1d439835) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb613425843) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc5388f) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1de3ac678af)) (.fork (leaf 0x13e2744d88b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xce19431823) (leaf 0xced96242)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e636c698c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x6b056)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f63bc7586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xbfd782ee)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf61cc2d83b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x2023e440879)) (.fork (leaf 0x1e22c457831) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xdcdb2362)) (leaf 0x1151c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 12 6 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b232462889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1be2844f88f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x104a07) (leaf 0x110619430))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1de33c5788f)) (.fork (leaf 0x1e22c456891) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235462855)) (.fork (leaf 0x1021c436851) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2402803004003004)) (.fork (leaf 0x1d62b45588b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1d638c6586b)) (.fork (leaf 0x1aa2744c895) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xc2d7e23c)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xda1ac2682d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e2444788b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb1d5c2b6)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c23646b8c9)) (.fork (leaf 0xea1942a835) (leaf 0x105603262))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xde19c17827)) (.fork (leaf 0x1de2c45782f) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x2023c4768d1)) (.fork (leaf 0x1762744d88b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xd1d9c244)) (leaf 0x37c3f8600bf1742d85703e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 9 5 (by decide))⟩,(low h 95 [96, 93, 91, 87, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a233c6388f)) (.fork (leaf 0x104169) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1822844f891) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x15226444809) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e62dc59893) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21d439865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb212422809) (leaf 0xea1541a815)) (.fork (leaf 0x1da2c45682d) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1422644b889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xc9d8c240)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1b6354698c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x5)) (.fork (leaf 0x1622a452889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da3ac718cb)) (.fork (leaf 0x16224447889) (leaf 0x13a844))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb9d6c236)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1021e43a859) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822c4578ad) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1422744a88d) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd8daa248)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b633c6588b)) (.fork (leaf 0xd219c32849) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x116a2b)) (.fork (leaf 0x14622c41803) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1da394568a5)) (.fork (leaf 0x1762d459893) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61cc29833) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x12222408809)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xc658523e)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e234467891)) (.fork (leaf 0xda1942682d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f23a472869)) (.fork (leaf 0x19e2bc4788b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xb5d64234)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c23646a899)) (.fork (leaf 0xee1cc33837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1722d41c835)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xd55a3246)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 10 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1de33c6384f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1141f7)) (.fork (leaf 0x15629c51883) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ea3b472865)) (.fork (leaf 0x19626c45883) (leaf 0x118629450))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1ea1d439865) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xf616c1d81b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xcdd94242)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e635c69893)) (.fork (leaf 0xde19c2782f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x6704e)) (.fork (leaf 0x1762bc568ab) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f63bc758cb)) (.fork (leaf 0x16625449883) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x11d88a)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf61cc3585b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xee1cc33863)) (.fork (leaf 0x1822c457831) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x142854))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xdc5b1360)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d236464889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11161b434))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1be35c4f897)) (.fork (leaf 0x16e2d4598a3) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x103145) (leaf 0x11620c05803)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xc4581300)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e2344678c9)) (.fork (leaf 0xe21b42682d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb215422815) (leaf 0x11a804)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235c64859)) (.fork (leaf 0xf21dc39837) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1de2bc5388f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x17627c4d893) (leaf 0x140850))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x123816)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19e32c6384f)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x14227448821) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x13623445883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1de3ac678cb)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfa1d439855) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd216424809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1da3945686d)) (.fork (leaf 0x1b22644a889) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xcbd9031e)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x5602c)) (.fork (leaf 0x1d22c454889) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63b47586b)) (.fork (leaf 0x16228448889) (leaf 0x125643484))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xbcd722e2)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f636c4d85b)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xf61cc2d853)) (.fork (leaf 0x1822c4578a9) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdb5af24a)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d636c6584b)) (.fork (leaf 0x1d21e434867) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c22844f89d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1d6394718c3)) (.fork (leaf 0x18628c41803) (leaf 0x114621440))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1762dc598a3) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b235c69897)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x13a2340e80d)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xc7d8830e)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21bc35867) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023fc7d8df)) (.fork (leaf 0x15229c52889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1131e9)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb7d68236)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x1ee1dc33837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xda19426845)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17a2744d895) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x124818)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21b43584d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023e4748d9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15a2744688b) (leaf 0x1378be))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x17e2dc59837) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21d42a835) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xda19416825)) (.fork (leaf 0x1de2fc588af) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x114a27)) (.fork (leaf 0x1b627c4e89b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x122814)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba354698c5)) (.fork (leaf 0x1021c437869) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x73066)) (.fork (leaf 0x1762b4558a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de3ac6586b)) (.fork (leaf 0x16a2744a893) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xc0d7a2f2)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xf61ac2d83b) (leaf 0x134838))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd219c23827) (leaf 0xdd5b3364)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a232462889)) (.fork (leaf 0xde19c23827) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23d4798d5)) (.fork (leaf 0x17e2844f88f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x102a03) (leaf 0x110619268))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822c456831) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021c436869) (leaf 0x12e82c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1d638c658ab)) (.fork (leaf 0x16a2744c895) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x11e88c)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1b43584d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3ec758db)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15a2744680d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xb155b2b4)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1d42a835) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc4782f) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x2023c4778b1)) (.fork (leaf 0x1b62744d893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe619431823) (leaf 0xd159b244)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a233c6584f)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1c22844f899) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e6394718a3)) (.fork (leaf 0x19224444809) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235c63897)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xa212422809) (leaf 0x13a2540e815)) (.fork (leaf 0x1da2f4588ad) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13225c4a889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x120890)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1bc35867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d22a453889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de3b47586b)) (.fork (leaf 0x14224447889) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb956b236)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021e43a869) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622bc568a9) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x141852))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd85a9248)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d636c678cb)) (.fork (leaf 0xf21a433865) (leaf 0x12781e))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x12622c41803) (leaf 0x1358ba))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762d4598a3) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61cc31853) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x18620c21803)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16e27c4c897) (leaf 0x13d84a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11f88e)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c234467851)) (.fork (leaf 0xfa1b43282d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x10813f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13e23c4580f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xb5563234)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1dc39837) (leaf 0x1328b4))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xd4da2246)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 10 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3ec3f87c0f71e43985b076)) (.fork (leaf 0x16629451883) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x19623c45883) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1722dc59837) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xea1cc32835) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1e23bc678af)) (.fork (leaf 0x1b22e44c889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xcd593242)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x6604c)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de3ac7186b)) (.fork (leaf 0x12e25449883) (leaf 0x126e46274))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x11d80a)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xea1cc32863)) (.fork (leaf 0x1822c457891) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xdc5b124a)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 123 [124, 121, 127, 115, 91, 59] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d234464889)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021fc3785f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ea3746a855)) (.fork (leaf 0xee1d439853) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762bc5588b) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1aa2744a815) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc3d802fe)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21b43282d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x19e27c4888f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xb355f2bc)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23646b8c9)) (.fork (leaf 0xf21dc39867) (leaf 0x106605262))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b62744d81b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xd2d9e33a)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 9 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19e32c6388f)) (.fork (leaf 0x1d61b435863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c22844e891) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1da39471865)) (.fork (leaf 0x11e23445883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1be35c678c7)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee35c63897)) (.fork (leaf 0xfa1d439865) (leaf 0x130830))) (.fork (.fork (leaf 0xd214424809) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1722644a889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xcb58f240)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1e635469893)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x87)) (.fork (leaf 0x1722c454889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63b4758ab)) (.fork (leaf 0x16224446889) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xbc5712e0)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f636c6585b)) (.fork (leaf 0xfa1ec3985b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622bc56831) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12589a)) (leaf 0x1181c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 12 1 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d21c434867) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1822844f89d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1e63ac728e3)) (.fork (leaf 0x18624c41803) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1e62d459893) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x19222424809)) (.fork (leaf 0x15a2ac5288d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13065927a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xc758730c)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1da1b42682d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e2bc53827) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x19e27c4780f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11b806)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1dc33837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xba15426845)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1422744d895) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xd65a5348)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 10 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x129822))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea39452865)) (.fork (leaf 0x15a2444688b) (leaf 0x13783e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1da3ac728e3)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21d432835) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7a0d416825)) (.fork (leaf 0x1622bc5382f) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1de33c5786f)) (.fork (leaf 0x17627c4e89b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xcf597242)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e636c69893)) (.fork (leaf 0x108a0f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x72064)) (.fork (leaf 0x15e2b45582b) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de3ac658ab)) (.fork (leaf 0x13a2644a893) (leaf 0x128649276))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xc05792f0)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1f61ec3985b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c4568a9) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14167b284))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xdd5b324a)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d232462889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622b448831) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021c436831) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x640a813024043084)) (.fork (leaf 0x1762bc558a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1d638c5586b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xc357f23c)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1da1b43584d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19e2444788b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xb255d2b8)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1c23646b899)) (.fork (leaf 0x1ea1d432855) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xee19c1b827)) (.fork (leaf 0x17e2bc5582f) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x2023c4748b1)) (.fork (leaf 0x1b62744d88b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xd1d9c336)) (leaf 0x10d1bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 9 5 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x128820))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1c22844f891) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19226444809) (leaf 0x13683c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1e62ec598a3) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be35c698c7)) (.fork (leaf 0xf21d439855) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1da2b44682d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1722644b889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x10aa13) (leaf 0xca58d240)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xde1ac3382f) (leaf 0x12c828))) (.fork (.fork (leaf 0xa611421803) (leaf 0x85)) (.fork (leaf 0x1722a452889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1a224447889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xba56d236)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021e434839) (leaf 0x133836))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622bc56891) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17a2844e895) (leaf 0x13d673282))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xd95ab248)) (leaf 0x388350660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d633c6588b)) (.fork (leaf 0xd219c32829) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x14227c4e899) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x2023846e8d9)) (.fork (leaf 0x18622c41803) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12f82e))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1322240c809)) (.fork (leaf 0x1622b45588d) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc6d8623e)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e234467851)) (.fork (leaf 0x1da1b43284d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x10ca17) (leaf 0x10ea1b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1d239464869)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x139842))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb6565234)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235464859)) (.fork (leaf 0x1ee1dc39867) (leaf 0x10960b264))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1722dc1c837)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f63d479873)) (.fork (leaf 0x17627c4d81b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xd5da4246)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 10 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x2023e47b8f5)) (.fork (leaf 0x16629c51883) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1da394628a5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x17e2e45b837) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xea1cc2a835) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1422741081d)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13e2744d893) (leaf 0x13f84e))) (.fork (.fork (leaf 0xce19431843) (leaf 0xce595242)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e635c69853)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x6a054)) (.fork (leaf 0x15e2b45588b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f63bc758ab)) (.fork (leaf 0x16625c49883) (leaf 0x13b846))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xbf57723a)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c23746a89d)) (.fork (leaf 0xf61cc3583b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc48831) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1428d4))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xdcdb224a)) (leaf 0x38c398670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 12 6 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1be35c6789f)) (.fork (leaf 0x2022043c861) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x16e2d459893) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61d439853) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xce12423843) (leaf 0x12620c09803)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1d632c5586b)) (.fork (leaf 0x117195) (leaf 0x12d653278))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xc4d82302)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233c64851)) (.fork (leaf 0x1da1c43684d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63cc758db)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1e23a472869)) (.fork (leaf 0x15e27c4788b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xb4561234)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646b899)) (.fork (leaf 0xf21dc33837) (leaf 0x107607262))) (.fork (.fork (leaf 0xba14426845) (leaf 0xea1cc1a833)) (.fork (leaf 0x1de2bc5382f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1b627c4d893) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x123896)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x19e32c4784f)) (.fork (leaf 0x1d61b43582b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x14e29451883) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x19623445883) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x1722dc598a7) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfa1d439835) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1722844c889) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x121812)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xde1ac2782f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x5702e)) (.fork (leaf 0x1d22e454889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1a22c448889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xbd5732e4)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x20238440861)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e638c59873)) (.fork (leaf 0x17a2844e81d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xdbdb024a)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233c658c7)) (.fork (leaf 0x1d21a433849) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1ea3545a875)) (.fork (leaf 0x14227c4e821) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d6394718a3)) (.fork (leaf 0x13224444809) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1762dc59893) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb212423809) (leaf 0xda1341680d)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xc8589310)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21bc3384f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1622a453889) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f63bc768eb)) (.fork (leaf 0x10d18f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb8569236)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x10e1d9)) (.fork (leaf 0x1021e43b875) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xea1942a845)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ba2744d895) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x124898)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xda1ac3284d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13a2344580d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1f63cc758e3)) (.fork (leaf 0x16e2cc53837) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1d432855) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x15a29416825)) (.fork (leaf 0x17e2c45782f) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x2023c4778e9)) (.fork (leaf 0x13e2744d81b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd619431823) (leaf 0x122894)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021c437851) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x79072)) (.fork (leaf 0x1d62b4558a3) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1aa2744a893) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xc157b2f4)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622b454831) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14227c4d897) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x12681c)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x4ae09a8267021604aa133c10117a9099653a8d791aee0a6453e41e383c629c20b2c0cf02ca057a080cbcd02022f3a131ca7b12862ca44a24261911e29da12fc32d064a02e212ec49d14fd096e3da860884b3247448f80b684af1ab45364255897229fa033c60d00ce094e30c80ba831706240c580b284a329d40f38308849729dc44a8b29112d019e30680670c11091e4488a76848b24fc53d41f183e202e211ec199037d08d636a8a6e84671d943af8a8a8463234c46680ba845f22c453c421f860629d210dccb1198d086667e81f519fd085e45b8b0d1161084644c8a7682b729bc0b08ac502b5083e77480df1dd508366f88e0683fb39a40668e6a83d73c2c0f541fb95d6127a0fcc75114e107de53a846f0605073e0e78f1483d7073c78941e7922629e20f2c4a1159e125a0efc60f1602184203bca6d0d5a01dc35541dd94ea119418241db8b6e15e20ecca7508de0c120ebc4b70939075637286e91515073e78780e11e2107363048b110c1505860b08a6e839317d458885f280d301a405d41c794da1aac58c86a8838b027c05d41ad835a29da0e0ca75037e2b8418141bf860e29d20dec65114f50236456808d116506e606c840482b7056c53741b7878a06ce26a8496836313645188a70835722f40d541af86760cf405941ad813222540d5c8c10175068e26a84d70e9d067e42e8861016d026653b8891013222520cec65914e2135453e4199861a0c4c05c41859e623d0208fc11f1ac5060e08f8d608303047c6af417f823e35720bdc11f1ab503a60748c7282ef03a4638417381d231ba0b8c0e918d9058e0748c6a81bb0374632415981ba318a0abc0dd18c1055606e8c5e82a3037462e40ff81fe311a0a5c0ff1889052607f8c42828f03fc620414581fe30fa09cc00b186d04de08c8be6826b04645f2413382322f8a096c11917c104ae07c8bc4822304445da412982222eca089c113174d046e0898ba481e32e5c08d80f11711049e08d8b84824b299414541238fca29ea090c6e30c921ac208fcd570002356208ac15714dd043e53686b115fe1aba085cbbd177e01862c5806114ed04062d08a7881ff30ec0608c3c81bb316462d80db81b6196c53880dd14f9036e53780db14f903d66248abf189503ae63a8c7701fe042c536867b14dd03a663380c718d103966148c27156e2ffa04dc09b1825002e0058c231826039c00581170232308c0728bd717ce2fdc005811901f2308c0728c25181630345ff8bf317ca047c5ea40e795662faa072cc13179a2aa45e7400b824203a408c8be9022e2f6c08a8bcb02222eec08780e701d603d408080e500163cfc79e8b4a8017002c5ac40e581ca2d9a080c10116e103d607a8b7e81d703ac5c740e781ce2e7a087c10f175903a608c811701f204440898bfb17fa2fac5f38bd717b22f3c5e38bb5174e048c07880e9170e2e245c18b7700b22dd2091cb970c0e2e4a090c119022e03e46078c1117fe04745fb8be717b2047e5e28bbd15462efa08ecbff155a2faa08dc11b16e602f45ba411b81d22dda08ccbdd01862f7a08bc0f9022a2f2207cc117023203e407880e917322e6c5c98b8717122e0c5bb805716e904660898ba8822f04445db4115822a044c0878baa822b04445dc41139742000c5d14111975e02fc5d8410f81ce03e45ce40e781d6039c5c640eb81ea03ac5be40f5820203d45b741018202043c79e8f3b1691043e0058b56820303945b240f981ce03c45c540e781d6039c5bd40eb81ea03ac5b640f581ea03e479d8f39168d03e60058b5481eb03945b140f181ce03a45bc40e781d6039c5b540eb81d603c479c8f37168903c60058b5281d703945b040e981ce2da407480eb1e6a3ccc5a040eb80162d3a074c0e516b9039e07380e91e6e3cd45a140e980162d42073cb5f01cb29a45ad400b94ca2d32004c00915fa002a071c00915f6002a070c00915f2002a06fc00915ee002a066c00915de002a003c00915b2002a002c0051536001a063c0051532001a061c005152e001a001c005152a001a000c0011526000a060c0011522000a05fc001151e000a05ec001151a000a05dca6b14ce2a1a05cca6914ca2a1205bca6714d62a0a059ca6514d22a02055ca5d001502a651d800a814f272400540a5938e002a051c9c3001502864e0800a813f2034003409d900e001a04cc805000d025e4008006811b1ffc00340838ff6001a040c7cd001501fe337800680fb19b4003407b8cd2001a03cc667000d01de332800680eb198c00340738cc2001a038c65d000d01be31c800280db18cc001406b8c5e000a034c5b1000d019e2d2800680cb15b400340638ad6001a02fc563000d01762b0800680b714cc00140598a5a000a02bc52b0005015600385290009014e00385270009014600385250009013e00385230009013600385210009012e003851f00090126001851d0001011e001851b0001011600185190001010e0018517000100e60018515000100de0018513000100ce26f80088063120c004402f854e0012016c2a1000900ae133800080530994000402784b60022012c0e70009008e03b8004804301c4002401f80a2001200ec04d0009006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800f0005) (q (ReplayFast.packedGroup 6 0x3272003c265023604b40038d6c84cb09946d4411b84fe046c1838d2e84ff09d41828d1884eb09ac1818d0484d709a41808cee84d309a413a8cd884d3058c1358cc882c705440b18cb282a303ac0a88c9e81d705140758c8a84cf1bc40bc827e841f141421240f181e20c22080c0f1182e04041338c2e828b03c40a2820f1831060e0c1826884e309c4134434b9d623b121a4ceaf1d890d1e7588ec286873abc76143419d0a3a6a19cce851d310cde723817e8667387c71a432f9c3a38d2196ce1f1c650cae70e8e32865337c470443279be6381a192cdc91bbd0c8e6e58de08643055c6d9411f9a46047a18fcd25023d0c7667d8d0e863733e4687431999f6344218bcccf19c5002e0058cbe8617002c65e4309982e0512078c30901e22fc2184cbed180904de78c813682ef3c5c09b41599e323c720a5cf171e3902160428ca682230214652400b810a002c654410b82163232042c309029605dc0ac808502223152184c10b19210a5e0858c8e826f3c6c09b41cf9e1a073a134cefb04d109f677b829683073b4c0c142719da2060a0c0cecf030109b6766818082ff39640bf41739cae05ca0fece5503fa09b473141fd83fa39c20abcd7302ad05566b88154828f35bc0a3426f9ad604b2132c00704de09c46b482651af509c61388d8884df09bc6cb411f9a6e047a094cd330251049e698812682f734b408d4007860e05ec0038d2b04fa34fa003c0071a990c1e68a83059a020c0e675830199aa09d6662826b995e058e64d815181d6321a0a2cc2d020103ae13380eb02c605446268c2b028903ae0758c7884cf3054107cbed1801034e5c180d2830b2e040694137830a04dc1338f26826f04dc7974185830a083c1338f24841f04dc796418383063b9c1358edc8307083c778418183023b941358eda8303083c777417f82fe09b4733417f83fa39d20b9c17304da39920b9c1fd1ce505c60b8826d1cc105c60fe8e6e82af055c0b882651b0505c61388d9082af09bc6cf415582aa055c1328d8082af09c46c7415584de36720a3c14702aa09946bf415584e236320a3c26f1b3504b6096814704ca35f20a3c2711b1504b61378d98823f047c096827d1a8d04b60038d548253060c094827d1a8904a60038d52824f0604093827d1a85049e0038d50823705fc08d827d1a81046e0038d4e8217042c0b9808518a2055a085c0eb18f90406080817102aa051c627410181d631ea069c12d0202042c094811b024e09d2056c0c1020a034c05642ff94da269432886b083b7030408180d5015902fe05f81da8243048453641b7836e29fa004c46b00120e7c278850c827f17dc58485fc827b29b409e8abb027d0bf62c380c30eee23642da42fb94fe127c576849a811b023453c42f98db229ba17bc49f14fd0bd624b8a7e85e71d3c53842f18e9629c2177c6dd14dd0bb63598a6c85d70d6453b42e980021f6a06fc0df13950b9e4a08a7a81c3038451f42e5800a203a071c0e30a0d0b8e06185b485c322d453c42df915e29e216ec89314ed09ce000827285b7030405640cd819a0ec2166c0c70ce105760ae8a6e8597103453e42c5881629f20a1c14314d905060a08a6c8583030431d41e983d229c215ec30114e90aee1718a7285730b7c53942b7928629ea157c94514f50ab63588a6c85571aac53642a9928e29ea153c0e314b50a961848a7485470bfc53a42a1916629e214fc8ad14f10a3e0048a62829324f453d4133893229fa089c0bf0af1039e004850c810b05240428c31184e187c6144085851e04cc60980e70266304c1478085022630145f6812d0202042c094811b04ea049c5c08a9d1705039e5ff8c0301ce044a042c08517d508c671082311c4504ee09d8a6c853b29bc08280d302290a6e65586eb195909d613a8b94826704cc60d426984d23c1214bc2691e050a3e0998c1c8217042c5e0410182022f42145cedf1dc211dc53e42899b9a0c546e7428599fa1d7467f42839c42230c711428199fa1d8c67f427f8dee05f405d8005017109f669e812b1a7509ee6858d0d19fa33fc6788ad719d109de3a48a7084932aac1c441e581b210320afc15f14dd06f643181b3836629fa09cca7103da07a2079c46f01e610ea09ac67f0d0a02da095c2490f8229c208ec3a1074604662cf8608822f079453f40ff86d6230c53b40f9860a29d207ac6930d2a02da074c40914f9037605e8536818b1a3c34480b6813703140de8a6c801703d413b80e901ba044462b80ff026a04ac00580f9022e046461b8c271872047404d8beb1852176c5df409b978a2f6404d8beb185217fc5e7409b97ce2f545f28bf91816026c60f412b82562fcc09c80e5180d04d609c80e5026a302c610800b187109de0758c8081eb32546498277190603d464242778222314c0ac8177029703ac63f4111829609dc0998c21022204d46064277986a04cc60d8c13186630a455c8c26826704446048c07023a044e0788bee822303c40958bf481e304cc13b827b0222044c13a80f084f7042c5e1427782022f4a13aca7504ea2e4c2ac8b9084eb29bc5c980411721001e6a480071a9509c66c280051b0d09be5398d93057e3652136ce5b03ce3972135ca7304d629ec76a89ad1dad09ae5368ed508b63b5a134cf0104aa3bfa133cf2101c63c8a09bcf2900123caa09ac12b17f204dc080811717ad) (ReplayFast.packedGroup 6 0x32b464c8acd192d05ae53e84d50371059e0b581671511113e2bf8112889b29e414f8b3105bd112e642826514da32d465b83ad192e046a224c39514e511063d985bb0c1d10de53686e30c960ab21e4c7ad0c36184a1e3c7e3052d0e8e1c88a888673161430b85fa863b0f1c1e483fa86330c7418c8cfd19fe33d46748ad719cd02a612280a9056d05fe12a841c827705fc09d414782fe0ce2093c127028d0d060428cba827704ec1a0418582763a5a0abc1851c4e39020aac1550746055c6da443582aa36c2203c1551b5d06160c2840682e739140b943fb812610d211cca7914621374538417184721e9c53640c584b20312009c013086d011e023817087f301341fd4363820a0fe21aec7150b020d72076c0ed06c5079653e84d503c90d861e48360824b0a1c092426582f6099221fc81b103202da21cce4302e5031605b80c50cb21c34218443786be09ca21ac095016510ce536853d066d10c632382c083fb07f419c442f82a2058c10d83ad192d0dc61b88a79050629da020c0410ab229ba216ce2b0857101c71f81848853253c75a44278bf22bfc2fd43b78dce0eda20cc71f0e3a02da1f6c07d01750dc671083711c450f7e7438e911d5a0d2c13881cf07be07ac13e83ed04d90d4e50d82a685d3167c53c417184b21f84174414386a605c20a0ca6d02862a7c0a042bf8b8615f4387841881f703dc07d80b283970afc53940238396008c0e843bf94e2339c1428cf11a0d0e5e09d839682cb059453741f1877e29da0f7c1ef03e1109619884b70945107e53d864b04890bbe53786e30cae0bba20eca7f09aa063417d441b94e2017c0398068883321c42ce8112850333f467f82810eda2a2a13dcd0d04f6339c678441782020bcc05d4299853229f220ac13b1d29104e2c280ba8823107c53e4361820a0d82207c09b029110362bf87e1016d0a1e1438a7284ef1ecc13b440b807e07da0bec17d14f50f863cc80b514d90ef61eb8003017105f61738b15055105e66558cad02f205f405c42538c2e094a1c7c0b101960b6a19bca6d0c9e26941554041808229d214cc29914e90a5e53b83bd05b9034e0698ead06960fb41c7428b81a60e3a0fec3e1066d05c614583e102e106161f081fc82f7061414b4035874605ea003c185074600d40038dc2828f0e8c0a34275830a00d413a8d1c82ab0e8c0aa432187460c82075c035030a03aa042c18501090c160c28035060909ae0c2803504d504b601a8185025909fe0c2803504fd102601a818504ea345a0b1c185006a058a0a8c185006a05420a2c185006a0512072c185006a0392134c185006a09a4679431780160c5a138c0d304e1060e06981828303034c0c0426d81a609b21a0c28b06810ce6145833882e70f840b9417f87c239240bf440785163a0209dc28b1d05041e06b82da803f04ec00f81408207040c08380b2880b03640f44403956a089a1ffc2191a150ff64cf89a315150fee027854900cd03361f380cd15110fe623380d502290bb653682ed162a095a1dfc8f3077d0fde67e820b19fd0fd62cb822e87e730a430f8c2687e316fc5f543ef8212090c11343ed9d823a7c75343eb9d660f5c75a43e9806a06140a8821b02c60a6c64c43e7861e0c4454443e583320a4415243e39b7229d46ed8ddd051237046d08daa8617073c13e81eb07bd04462108a7c82171f84122400b830a0c2c0888c9706ca042c00541118222002a1b2c3ad19050a2e73b83651cf10616624809b1895034e1458a74806b00d40698543030900d65368a73030a00d406943a3874629ca1f0ce4d0732392a1efcf1f026d042e085808487bb173c2cc811281fb03f41edc46508750f6614d8c8487af25644ab80ba87ab11e4233899487a702dc06285d30a9e03721c5ca4b07150f3e53680b7026a190c031405980b2015c304405f8c1e017c304409f812e027a1e1c61b0c3a2a2a1e0c6170b26184a091ca7702460efe2c48246877b2c2410843bb8c2e164c30743b988ce10ea05fc599017d09ce149827287330ee41cc8a72877323ec53b41cd8b3e07321dbc6e301750ed665581751959040667e876719fd03c614d8c990235039607880e502010ece6d58dc0876332ac37f8cac875f3acc4ac8eb4875b32ac0b68cac842f085c53c40e994fa03a457082ca87573a4475343a999a6336a1d3c135074d0bce67e876b19fd01ce179807304ed0b2614a829e83230b2416180b2831f063c0c880b2874f18f416043a59c3238ba1d1cd65050e359a14ac29504e5018e155806305590e5e74a83939d563afa07fc0ff01710e3e138826d039e09f40a581eb02ed0e2e4db828e870b1d6405d437d99b633c21bdc5810225027e04f82e080d329e42cf82a1011a01a43074373848a01ec154436f8c262c34306436d8c2e1654307436b94fe064c1b4c4b702650a1e091828714ed0d9e340867d016d0d9653f83cf14f90d8e05a836181aa0b6a0c5c5850c2e17e204ec2af013a0912056c0b3031602b20d3c1a7034a02ca1afc3cd079602ca1aec5cd02250d6e05a81ca86b30c5453943559d1a3a8a0b8ce7d1ca205c21a9ce271c750d466fd8e16869f37ec708434d9ba637a2137cda71b7905ee0bd826e8613340c68b43079a063472182c26919d90c0e66b8cec8603335c679416382c6331a075c0eb194509966448ca2825b03ac64e411b9912))) (q (q (ReplayFast.packedGroup 6 0xc1c6d542e38b0e165c1714507866a2bd40eb450595ea04ca281c0e5023513866ed849089b30cec1fd44cb835e06ca0ebc33103ad034e6e28ddb06520cac069434189960d02160c91f0e3a190432a82c0897703bc27840d39b82124424d8e1901a5128e7438354893b334c66d830109c1126651784a2878f334c135847f09261022100c4cb09520bea0ffc20103fe0f9a025c05100960f1a227c5c1089d099e1338caa8907120c75d43bd9d660ef475a44959956127465643df9bfe0f7a239c0410c110c7e1b483fa83530cec1394011835200442394155863e055208fc11f02a90c8618f8320839f047c1904159839e05620a5c1cf02950ca624a8328892f12547024491892a380a042c085093104a6690812888b332dc24b4391956a0e421e9c43f07a506260c484d8808f12ec53f40138086011a007c00f0025038e22c80e288631c34218438b8f860e2a22ec49114f50d8e1b18a6e87f30fe41df430588ba0efa01ac305006909de538859f04ed0dee2ce837a86a723e41a94409881200d21efce2f1c2a0f7a15dc1fd1c5e0aea280c1e3004207a2276cd07060d0fe6276845c84eb013c1fc412784ea049a234c22d08d113ce7058e1889e308b40c9822688b71654171406784a6116c033439386860e4a184c21b06010c161828219061108d62a78234885f23cc2de842e89df072c21f84768897112c24b44ed9a0e13ae1428ce889cf139c01a44e997fe32145368c1307e60fa20c2c1851d55139e267830884df368c5398a751b720a2413744e59b82126a271c47514dd13861df82191a0d09061e683cb07f504e653882410271034e7178dff0872385409d842d01a5137e68f8128872329fc1c18093012a0d7c08b40e389d60e4407144dd996a125a26cc0b5020d0f7e21c8e2b082a10ac1ef426784ce32b224dcdd70935135e08d821a8337065c0cd80b287bb1c3c1ee40bf8e3e02fa0a0ca6d07f602d40a044d384363372267c21b060513366d68dc089930c0c23f44c79bae126c6ff414194da08b40778140891f081c0028416877f337467383bf19e2123a262cea71bfe3a4470a842c8987346c09344c197fe304c1f98304857710e41a184151d563afc136830a846f29cc159838d07ce0aea071c23701c509fe13f803487270e4c145439b9d6601bc75a423b84760e6c07144bf84de0d3a1aec59b06b912f61448da0897713341a0c4a905ed09be137834089731c3438780b6896b150430c813e896729b433c89a5086d08a611f8229044d12c6129813e87eb29e446083f4889f1c7c22744af94da1b9c2a08256895b095417b44a5992e129453744318d121964218444f8b3a113a252c12d094912ae0d585850495063e04a818e830f061c1f7401f8376007a253c38d14e50da60cb8368894b086c1ec83e88947244414740bf8afe02fa250c1f3078d127e3f08246893b1bc437b80ba890f1f8414b44858a9e02da103ccfd040e33fa1fcc25307f2152422dcb0d0c2510be21f83f1920e23ba1b4c0b505b50cd653f833106d109f606180ba845708ac11f822683e31f840f841eb84fa07aa193c335090e0c9a069c487030a034c22d43e9890a0fc421743df890e0f7a1a6c48507e20fa2145c48705150d0619a834c800f12141f88341000d09d61f8848504e90ca619a8328841b0cd410640eb87e203aa182c3f1090a0c12135c3f1090a09aa096c3f1025909fe1f8848504fd10261f884850811058e1f8848502c505461f8815081cb0fc4072421b890a086a134c48507e209a218bc485062d002e242800b199e33920e7c487039d07ae24381ea89370cd46f64499890a333224bc4851995125619a8dee870b1d5c1c2430b890e060c18544938432339a037c11101860f5a036c06d00de0912248c09b05ce2cec207448f9a12334c181448d890a0fc4096821b06ca058a183c307024d122604d8360815f032c05782da890f29f478382391e110cd66f183351bc629e44318de4866b29dc19a8de4881733dc13d420b881629d2103c20b040e02e2242ccc1032a330a1ffca7119d233d41ff4395872a29ca23ccdcd06b2373a1caca7707120e5423c44839d4e38ac235421191ce23841084481882a3aaa23fc30900690e2e485838a88fb29d423782b5054505161f8814488bb3374678845c88f7101c6e244798b120982100c19904020f9a16eca7704c22ccc16e414587e60512206ca77052e10341254477956a0e22239c35f03b50b0634982c0883b041408681ae874729fc1e2841c871b0e341d1425f9b9a097c6e7446d824e341c68d4025804a02e2235c42b1d2111a60c38402824f0d040934035868200d2094c34102510c7e1a0831e823f0d0408f445188a229ca1cbc0410a9e0452193cdab1b8e0f8c1918def064e380c1958e1903fa38bc1a18439072e0a2a1f1cdc707c510c648f84308753342c13d82850751044620881110171118e223826288c332ac3838cac88bb0864683445b9d0e3a421dec11107790fb603183ed0559038e25780e2888f111c53943c7878e29da22bc53d016d115600280ba88270edc327810e877b10441de43c7882606b20f9ca77117a0f1a0ecca75033207620f6c1f303da2a2200ac015001e06ba229ca7d08ea05aa228c45b14f62694536433986722bfc0c543419a5205c46934085868202140dc8ca0810b021465c41b99956) (ReplayFast.packedGroup 6 0x2b414e88bd076e0bfa03bca790b3e113414c845280cb022c5ff8a730bae004c23786830f32024460980f319060fcc1a6814502f602140788ce10f261c2c6698cdb19ee09ec0c983351bea3bd471b800b063229ec0328db914f20a0c70582891d0e01dc0f38305060604a40aa8325041a0cac0fe808f1d0e38dc7058a790506004c045879914e6175c237868303261e4c19a8df51b720a245ff814502f602140798c8301e233843858cd319b633dc13d800b063208240488c1307e60d34182812902aa0c94106832b03fa0c0c03b81e71dea1c7438f8a7b00ca0c4c16a839b091e0e246d18307067e101c6d583e3051e12442798dff1c5e38547158e9f0415023e10f803b0736123c18384351b8a376c2488e191c5e10e420a83471b4636ac1478dff1c2a38ac2158e911d5a3afc18581811d763a7c753408990b6113c3cc80130d061e4c38e842e80ef175c0488a79023201040458a7b0f3229cc07985d70d06019400981930f2602242378a79002e006418981d9043e0a642cf80768113123c1cd83351bea1c2c6698ef519060fcc7438e371c1629e41418db905122ffc0a2817b010a03c46708cdb19ee09ec005831919e2341c0948155064a083419581fd0122368c6098407069a37141818ddb060e12446d58e19051e38bc6ff84391c2a1054715834708563a447568ebf0616060475d8e9f1d4d01de22681b106f2045a023c30d0626011a034c05f00d101be1d884610175011e09181fe80570a641284027875e12ac1f5401394fe295400983c514f9004e04584fb14e6009c4c5898108de0b1c53d89a50f3229e4079868300560634023833500de0cec20e833d0876110c21e801308de0b1c20e843b087a110c0c68335008e29ec4d287990b7612d453c80f30d0602240528a7c802706bc05680c101360aac29e8013016e02fc0528a7c80df06340db8a7c805711bc1638a7b134a1e642dd84b501e61a0c0158a7103260cd403b841d087602240d7806f013e079c0478062813f29e42cf87b314f616ec3cc82c708de00fc04f8a7d00c60c4c16c40778b761e645388193066a29e42278a7b096a05dc28a81f30fc201dc29e80b714fa03040ac83fa8027049400940a5831a29ec015817f09aa002406c81f3027201dc2a18236811f00ec18981f681130b1c53c844f0b3e1ecc53d89a50b761e640798683017a00f404481e708fa0a6400980b7018202540d74089817a29ec53c80890c9619140d580b705421f840d884ad0a29022653d8263013e023c1dd40778b761e6403b820e80df098c04d836114f9018e53c8a7d06c2035404d82ff08c6018c03e806f03560b1416582990a31009e27d833f022e009c53884d514f9009e4c0809114f20b1c27d8a7301e60cfc08b81b110c2217453d89a50d0600ac01387990b76064c0bb80890fc621fc43e85f90316094c3258086811316ec3cc8a790b3e29ec0be8245083e191405b853d027e0bb4107861b0c3a029404b8951089a02ac5228a8a810f0fb4157402794f2167c3d984fb022e06c4163846f0476022412481e7073e175c043844d023200fc14c829501f20434059819b062210ec060813305ae02dc25482370a9e29f406a8363004e0572107c7990961082e0b984151d560d2c75f830b03023aec2178ea71c6e11aa104c10909fa10ea0b7c16f0171081601d821e83bb36ac1f18dc709220c8c70c832906660aea004c4db049e0022015c02b14fd049614c8452821b043428941238412081405c40a9832e03b203fc0f106ca1372032c541027e0194176403188523aca017ca1d024500ae03f8345067e00ac04585bb0f3212d420e802f14fa01fc53c859f067e022c05f87b309ea29ec20e89a5058e16ec3cc84b5050e0f1434183b9032629cc07982d105f6096401881e7122207041058041007a184c0d7836101360bfc05482b7048a029450d83c2806329e42cf803f05b20772017ca71005e0f1453e402f831a13d42378a79058e10ec0238a7b050e29f40f2817f005e00c414b8125118206ac14683d7018e083c21142fb817a14f40d7848905550b661dd83a10381077653d809f02fa098c12a864b05f602ec11c808c813f027c05d864b07d901fe27a807e8293295421f88ee80ff022c0a4807f14e206340db8a7c80ff29e442d88f30b761e6425a87b30b3e29f453d8287078a269408b8193036213541ab817700fe12820a4c149078a29f20a4ca7d09ea045c23782c709aa08e45388a730292079c1c482d9021210ea0a4ca790b3e1ecc16385bb08de113401f8299021210ec16881dc80ff29ec325814900eb01d403f82f08a3306c410b403f808200fc304435786ae0d1409941e394e2135406c81e2880b29c426a840481e71114079423b888608ea078c26509ba03c422c45178c8a091208cc7b30231145614b841f0355144e08280b289f713ec53f450b9a0e04a20b3c04d0c9a142a09ec167027914466ed832889832ffc60984c107e60a1623f8285078d143e179826787ee099a1efc659033d0cbe74384911c320cbc0fe83de89cb36ac14742c38b3e0a82147ca751b720a2427241a9920a28bc3de828e82b30b0c0d4413782b204da212c18d084913ae18384eb024d09d602682748a1b38ac0b94469848611a211aca6f0f6a08d2285c70b070a1caa0bbc2550265052e0a581768a1309d425040d381a6)) (q (ReplayFast.packedGroup 6 0x38642488ddb1b8a101c0948305036e01f40768098815b07fc05b87e106e60a5c4d1899f113e02b20ffc10117fe05140bd808500160c6c1f98c1301d600a46708cf51a160c841d786951b720c94106832b03fa0e4c20a84391c5e38642488ddb1b8a101c0948305036e13a44d287990c9614f437186b482db167c3d981cd00f2010406a40758442088c1128a7b00ba05640b18a7703fe29ca038c07500e20ada0afc2c114e1035653780d5022b11d408a40ff94fe135407f411394fa29d402e8a7b044a088c110821d012a29fc10080d70226026c1f0818914da12cc4d2868314de057c0b682ac8403132c53f41ff888e11140048a6f01330264536416d82da1bfc536405d80ba29fa079ca75033211d410280f280bb0254049835f14f9013630c804d0f0a1e0402e806683f716140ec419b94da269429e819a83f3187447f860e83df193c35a41ed875a01da0eec207060d076630b88c108b5017602e813e83af05f417b41cb8bae295442d88f3120e005447741bf83ce0ba422041b7993229bc5ff83f3091901ee0fc807b05e105861c281ab05c602ea0afca6f02be2a840b040cf8b3e241c3d985d50c1d02e61d8827d011d000e1188003005d009601280cf017104d65368a7b0c9e269404e8135010d05960be80fe81a703940bd808519be03ac01480fd0252101c18b831b02aa0c947058a7914fa32640b2848d005e0c0c069409d94f6193c4d2809c81e70f9405c4009801203cc53640598b3e01620d2ca7f0a0a09720cdca6d06ce0aaa03ec14500f906561a683e914d905f611c8a7c82eb0b74130844908ed05a610c82f314e1059e2de890703bd02ae055807682c70b1c0be4045808a05a2078c16301e1045e0b18116804f009c53b405580aa059a079c2b501e505ce430837a82df075c53f41598a0e29fa09ec34114fd04961008a7e8097014c0254113879a069408340ff94fe07ec17a40bf8f7e126203fc3cb02b101b6430844e802321841ae400d801a0042017c0ff1c4100a6092807e8037006c00b808e802b29fc0178a6d06ee29cc05f801500c215f42bf816f14ee064c0b9401594fa05d45388a7514e602440178a6d11c60e0c473838706fe072c2ec843f03b209cc0148279050e29ec53b819301c607b410882f5040229e400a84d1117e22ec2cf813d14de1eec0ef838b0836186c1fe806c817f29d4539838311c2239c1c381cb022610fc06083fb017e09cc53e417587060e1c0d08a7d036505ce1168279096e0d6c1fd413d94ea29b4077818b061e0b44169813c82df01842bf81748227044c2cd8a7882270e1c1c188e70bb2044c03d8a7514e60244049802f14da238c470837f039605bc1fd80fb14fa05cc089807b032a1c7c17a829f06d213c414c8401025611cc1514173831229c20b7c0bf059104360ca8255026502fe1438279048e064c0bb40998f3205ba03dc195002a0bd2017ca7d0116239c470810d033602442ec84270c32185c53d83eb134a3a1c60980e502f60214005807b037e239c470810d033629d4539838303960f7421f80c107f629f40db827314f600bc53b407b99a6337c18c8bff07e603ac0df8a7514e60a246dc8da307060e1c0e5807b07060e1c1b5407b94ee37d40f681dd0132091c673841704a60a1c67a83b10c9609cc6858e9f09ba07641908cdb017e0c946788ef51a2608346838a791c16137c2618283080e36ac195828f07c637fc24b8e151c3638c4715814702e60d0c20a8eab1d7e0a2c7638985131e019403d82ae83db05dc0c98a7e837f29c40cd81be83bb066c0dfc383070e29fc0d081b314f9031e0638230833729fc04a809306be29f203ec4a500f900960af801d0049062e53a81bf15420a92086c383070e072c53a819b14fa062c2bf81d904e60a1c086418b83360e0c1c38a7706d5043653d89a5031604320ecc3fb018210fa0e2c09b016a071a0dbc27904e506c63d282a68337024c04a8a7f06be29f20c5c177032629fa07fce2306e203fa0bec4fd063a0f6a03cc54f0ba2096a038c07900e20bc20bcca6d0f420cda0b4c655074d02260b4808882eb29dc25b833105d504e609c8a7c803b057c00e811480ff01fc225416f94da19d421b415d883e071415441398522114a093ca7503ce094455081be80c7018c53c412589ba0a6c225407d992e29bc5368c830536135a03dc07d00f6043a015c2a1005608ba091c01505e9045e07884c2821b29ec40d843f04b2145a03fc17b14de3264650807e81fb336c1ff8cf7075103c60a2817b1942137466e826907f201da056c3c3088102ae13584ea814b33a4204409f94f2241c161408f995632b40bc8a6d053629bc1da816e811305d412b4077828a05ec65084dd0236086c24e8cd304d6049c249830680cb111407e406383ce0e841b6404789463af2004c2c7001100f653c8e0b0506077201dc85b07e100560d88a788013002453f4013841a0caa004c009078a29f2004ca73002611bc104843d088629c4121818d14fa05ac20282910012011c0f781ed00760e740fb401389ea004c1e28a7c8027175c53c80130f660222009c7b300261e6453985d708de1a0c0c98a7b134a03cc53c879304121c7c0328ce70e8201dc0f38015007600f453e81b7037a0bec0d7825900c50056121820914f211f40fb829905aa0e2419f833d002a02541fd821707ea) (ReplayFast.packedGroup 6 0x1453c402188c202e200fcc9914de29b464281ec800b0014538805d044a088c110821d003e29f453f81b309aa101417b81bb020e0cec1fd401d94e2036400e840503c60084012401f94fa29ec53785d7012200145388221044a017410e807101fe1ed413a8a7114ee06f40bf81f300ce02ec5398a750082030c03181fb0566070453f81f50332135406881e8800b29f42eb82210446089453d805d00e2001400f80950122008c53b8093043a072c53a802900821ecc53b806d0066010453b806d03e6026412a817703ae29fc17b805b035e015c06084848067094c0df8033008209540bb817f03ae29fc17b827700b606bc02b82db06d21a3435c83e105fd00ce53f803d008229dc06080d504ea00ca01ec1af0322048c17a838900b60e6428480568067153c0d58487016d00a63d9859f03f229dc036811906de019c1e4891103e622f404c825502ee286408081d714fe0bdc02d81af05b603d41fe83e10225008e53e8a75044a007c53b886300ba088453f812301221ecc0028071044608742eb81bd04ee036c0358005044a007c53b886300ba088453f8123037a09dc06d8a7505ea29ec0bb804f00a61f8c01185d7043a088c0388091003e29dc036885d1662089402e822114f6218c0bb8a7f024629d400281bd04ee00a4453891101b60bd4268859f0f66068c099803310b6018401e89510f66167c0fc836f0792017c1fe804c80c329dc53d87e303ce29d4112822102ee024c111821508ba0b9416d835907f60644149825102ea0e541c4845f00c2074c10184a68053036c2cf844102320b7c1298097010600a401e80b68047067c060819d00520fec0118a6e80d7019c02080570a9e0f7a02dc0db03c209da02bc11514dd0136522879b06a500f62a784e3072d00a653d891f00d60b9a011c29308ea0f5c162401f8442089402e8334800b001402e822504420cd453b8023037a29f2002c71d0f021e14038805d14f6089411085d700e629dc04580910046218c0cf8b3102ee03b402b87e3000a17ac2f28260800b29ec2eb80710f0a1e040398a7700ea022c048871d0046067c076804f00a60fac02b87e30442089402e8a7508f20014431813314fe048c0bb8b3119ce1c2c6698bff028a304c0bd83f301d600a466d8cf1062e021466f831901fa167c0fc8093012a38dc1418df51dea1e2c3c78e870446087410a801f00e629dc38e8023033e217453d871f0f0200f404d80b5033500f62eb80710f0a1e040398a770116024438e8023033e03b41128a7f00ba0884431812302ee2cc453a859f0446087410a82db01b60bc43c2878114ee015c30d8a7b0fc6167c0fc870b009a00f41fe8a7d14e61db40b682b303a6079c0308174807b1e3c02682db01b629ec3c2878100ae1c7438f870b0f160d4c01e8a7d03b629bc4d88234807b0f0c3b681d300c229f40e4816d0732079c30284ef01b9007e059819114fa0a4c705803d1b7229d418b808b17fe05140bd808519be0c640488c1307e603ac01480fd19ce29ec111821508a226940b184e914e6368c76383bf06060c840948325080e08346e28ddb065e0a3c6d5830703ba007c67e403d86a6017c154840f1d3e016c74f831717fe05140bd808519be0c6460983f301d600a407e859f19ce244405f81cd00f225cc0208a6f036e3b1c0ad8089077e0c0c6d181dd02520c8401e405b811a1f8c598819f1b7229d402d88a70c0a0b941ac80a1014e049c17c405b88f2013c5ff8145182605ec1f980eb0052167c67381cd00f2010402d8a6f036e056c539800907aa02241df8ec7132a123c0518da301a6095a046c3c3050203843b68d0703a604a4030815502ea079c08e8a731b4601e4020840714de06dc0ad800901120c0c76381dd064d00f621a803c80bf252c4a8809707862444226404d922205b453e40238bae08841128a7b00ba01c43c28a770122022c53a859f03f202543858a7f0f021e2c11182150046175c110822514f60174038878514ee02440458a750e16085400087e107f6017c0f38099009a019c0d580bb00820a5c061858503b2095408687310ed60e041fa8a73015a074202fc59f14ee110402f825303561fbc1704023883203b445e81f304aa286408682f703ae06bc1c0808d14fa24441c780570c360ff4539810102260b6c0118401033200aa089c09b016a0aaa080c5eb0bca092a02bc13f00ae0dba076c25300ce015c09f40ad853202c411e409994ee1fbc45e81f304aa075c10b407580ba072a039c05d044a088419a407194ea29f41108225015a044c0458a710f66167c110822514f601740af807500da072c71b8091013201cc3c78ef50e16334c70581591bea04046738bff028a0fcc0bd8c1301d600a466d8cf11a0e02146708cf51a1604a4005831b02aa01c41418ec71d0e3a7c5398da3051207fa056ca7702b101c61418ec714e204046738a7b04b202dc3f08a731b4636e40388289080e0c944d28dc5041a13a46ed8303065e0c1c2724099811608841128a7b00ba044c0488095039638dc538806d050601d4763815f0b3e339c743817d02ca075c5128a2f05ea29fc77a8df51d3e095419f81af1c1629cc6d18289015a04045ff814502f60214005831b07e6304c075802919c233d468583211c163a7c0b28df51dea0a0c1d78b3b1b720c94106832b03fa0e4c20a84391c5e)))) (q (q (ReplayFast.packedGroup 6 0x22ec26380311c2a0d0c286812c8107001453c402394e629d453c82b30b3e29f45378475026e29fc02b80e3004612ec0c9812b049a08fc120812507ce16fc1fd829304a200fc041403b818e13841d28439027613342638e15085a00ea047c0ef0b7a167c53a8a7d08ea04dc53f8a7300ae038c0c98241097608ac09e812b049a0fec1f380d5011d001e2638ce7000d00ee0c2834901d6047c0a5401594f616fc5ff80a701220fcc609805f010a00ec64180ab0016008c68984df02aa04dc5368a75002a29cc53b8e0b14f20a0c71b8df505123a7c6dc813300c2025c3d080131b4612d423d83eb09c20e9421c813b068603ac0a5803901fe1204743413397fe029c04883f31826017c0428c830156002c26f815514ee0a0c6fa8e9f00860154009809d074a10e409d8133085a38542638da3076504fe1d984c7011100ee53c8a7314de29d404a80ef056629f423a813714fe015c0718193035e06942548023097608a42df83fb025609341f38293054a023c020811c802b29dc47985bd14f200ec53f8a7d04820052067c85b120e23cc2de80cf00da05241608252826f13e453f413582a202cc05f82670a1504ce0c2834901d604dc08fc0390266046a006ccd3001a013a07cc2590269022670a811f087212040ad80eb029600e407f811b077a03e41d54007811202346d6800682373b0409f403d9d7e00f207fcebf027d031e6d680c681d73b1c08d40e58a220cb2055c0ab0815029624d8e00806303ac018400d801a03fa00fc01f14d9012e525804a8107039453a400d80be020a000c001021600341fd404b936e06a2012ccd307e60fdc0124045857e29dc42d88f314da1e842c48a1d00d2269405281f304b2012c25c80b7079e0112052ca77143a127a023ce9f1d263a9c76080470149049e1e280088193032453b412194de19e43dd82ee823329dc50e886503e1045653b81ab143a07cc0808160815329b453b89a5143a02a206ec1b506c102a653b8589024212bc0d6409994da1eec11682b308ea02a407780010526089c05b81530a9e0474151404399a629bc5ff80a71932010c66d8c1301a60372034ca6d0f420452018c031075e01a202fc09900bd02a6077822d015205340a04065856a019208ac685086503e61b8842c81eb0a640c540ad82322ffc60983f30159037607a83ad009d026e0558cf0801b026c006401f990a02ac66980ff003d01e6483836c8033334c6418ce7015a29c45368079078d005e00b801901e5023e53a8293056203e2027ccd31906013c66d8a6d0166054423683f719a603742368169011d036e0c9815881a72ffc06d40c9895602ea001c42d00063a440528ea7005e049c0648114817f142c06980be82af090418f41198232325c53784c104ce11fa08cc16908fd03fe0ab80ff02320f64059415b9d3e0d2207fc0ff02af339c6788a7108da143c06e405f814e017a096c4811d8e04b2021c043009d04fe763826c80d304fc03441459d7e060209fc7ad0f7e2a2a085ca7b123a042a052c181014900be1cd802f090504ce74383aa814b00f40524045808a02ea001ce9f14fa3afc7608eb31d6a0ebc75384210005010e1b28042814b00e40a54099814a0d9404c412d82363afc0a5826d007104a67158156824f0d5475e411f9c3638c2005c00b0631046e77a8270807b3bd40c140399dea07aa01bc037007200f2024c197009102ce05980ab809e02aa04cc09909b9039e106832c80eb29f41e58074811f0ec4230808e80e333fc0388cfc8193005c00c80e6813b368c064408f88aa023a043ca7b14da1a0c4d2864f013a021a08cc30901fd0416674810514e1034626980d0819336ac064410589a6041208ac4bf0285032606380c88227008c689410d94e233a410c84e68007000c748410599e203fe10c846c81eb334c06e40f1870638da076c109077103ae75989551d69039e12f8a7280bf013c02f8c84819303246dc8dc081cb03e457282bc81c316ec19c40a9831e100a027c0a909ba11640dc804e81bb0c2423680b901a7086406940038856000c71540db98260fcc09640d981de11a206ac907007d034e67384ce81a329c4674821919e2142a052c0a509ba11640dc8502810702ac2698c850536020c641405d862e017204cc09901d503266ee849080ab10d402a40c7886a371a05fcd09025102e668484c2810b0214670400b810a002a059c195060102b60ca83028157065466e40a9828a0992053c14502f502960728264803b0074537405b80b629fa044c0f1015500b60168a7080930414044404580920112051c9a7148623d40d840a18e1e05ca02ec31900ba047a04cc0e502f5025e3ac81fa811b09ac14280a4805b29bc12181a1021200b2044c0b101920f4416d401b9d663ad44ab8411195632b400d8021073629b437b8083875a29ba03ec47101cd01e623f801b08c2123a03aca7d0526114a016ca6f14e229f4233802c80e7052c27f813680e31d9c0fa8a7080d729b44d2810e80c336e453a8055064a12f4203405f94de325c14d804280bb03f426f405b834e06ca02cc07d060500be063802e805b29bc53e81e502d600b400e4057879a02a202ac3231b723712007c00f14f9013e0a2811a809b1e5c2c48a1d00a9010e65084dc807b010c3dd83d3120e0162019c53d03dd00a64a689531515009603e84c88047) (q (ReplayFast.packedGroup 6 0xc94009802514ee29fc0c9809106760cf43dd859f03f226945398a75056629f4061836d0672018c0fd83c1122223e43b4876b0ec2010404a83fb03aa2a2c0e0835f13620c4c18a819901be032c1c780b10222084c074848b03a100961f5802914ee29e4141809114fe003c7058df5002a36e45398a750512009c6898bff014e0fcc609805f010a334c02e8325002603f426f8193004238dc19f833b067a1eec13a82b30b3e04dc74f8a7d01f613641208157071e062402b8ce706fa016405c803b08fe00940388417033206ac0f9825505ee075c200802a8053013c04e83a5087204ec1a180eb029600e407f84811d0d009e0028a7880470a5c0ae40218706003e04880150f7629e413a800d134a29dc33c8db914e629d41418df5026e0a2453f8a7d003e38dc01083eb0046024400a87bb14f209d453a813714ee003400f802107d638dc6dc8a73050637d41448bff014e0fcc609805f010a002c53f8e9f14fa382c0898e871b46073c192801303fa0d0c075814b007203fc2408439074a138423d84df01fa334c218800e8047064c0d28e871c1609540f983b70176192c08580271a26008c05087a100660312013c64b134a01b43cc82c108ae1ad2011cbff014e02441f98c1300be021466980fd1d3e017426f8325002607f41a180eb029600e407f848108720e942708da308f5008653982b30672018c022401f81221eec13a859f03f2269453b8679026e29fc53e88f310b601e40b380370096064c30d81a5004e095405181f3094200a41db86570c960b340878233011e26c4090400d8b7e0032007ca77143a0acc2cf87bb1662067c05e854f023a0e5404982870fc60d7c03f80bb070a016c018400d804238dc04880150f7629e413a8bff014e0fcc609805f010a32140558a6d1b7229dc1418df5026e29cc53a8289001629fc74f8a7d001a0cf419d833f1c16003c2188a1d0142025c0c980fb03e6368c05d8495064201341928d1309b20264120801309be02d40838c9719ce045c260803a801f044c669809114ee29e470580211c6e00543dd827517fe029c1f98c1300be021464280ab02a236e41418df5026e29cc53a82891d3e137c00f805d00c2027400983a5007610e4011813b068603ac0a5803901fe1204743400d804238dc04880150f7629e413a8bff014e0fcc609805f010a32140558db914e629d453b82b3050637d409b8289001629fc74f8a7d001e01440068431143a02840c981f31b463a1c05d84950642382c02683250026344c04c81fd09be325c23d811709c204fa006c091002a1eec53c827514ea04dc53b8a7305660084007805107d638dc5ff80a707e6304c02f8085190a02ac0a88a6d050637d40058e9f19a604d40aa80611d0e382c00981fd068603ac0a5803901fe120421c83a5013a044c006405180a2014c03180c9008b11241c4402794ee01b412c81a504aa128416080b7081a1f8445f83fd06e5003e0108091002a1eec53c827514e629d453b82b30b3e04dc53f8a7d1662218442e8193034a095400780c5017a153c08e839501261f8c1af8067070a06f4018400f826e29f453f809114ee29e47438a6d14ea005453980211c1638dc3dd827517fe029c1f98c1300be021464280ab02a20a0c6fa800b1d3e334c013819f01820114020800f00c60fac09a815500c2004c0fe834301d6052c01c80ff090210e41d2809d02260032007c2b3071207041fd82cf001d011653b8a79004e067c0608cd314fe064c53e809114ea04dc00a8a73056600847058e3717fe029c1f98c1300be021464280ab02a229b46dc82830f7637d4144800b1d3e04741e08389026a044c049809507f60554030801f06be0a4c0078013037a0b3c01d8ce7031602b2018c65700f5009e669809114ee29e47438a75026e005453980211c1638dc5ff80a707e6304c02f8085190a02ac0a88a6d1b720a0c3dd8df50512002c74f854f1b460f041908135064a044c23d8013003e13840fe813e804729cc159809107e6304c53e8bff00360fac1cd83c700c6005c64b4021812200543dd8a7904ea29dc479885b00f200dc01380211c160e0c53b8a79050637d45ff80a701220fcc609805f010a3214055800b002a29b4669813502aa01840098a7f0326216c0a88db9026e29cc53a82891d3e29f40d28e8704aa07cc0678d13003e02741d28147068603ac0a5803901fe12042868e15098e368c1d9402194ee028408c80c4802b29ec2df8a7f14fa00541e683cb07f5005600a8e370106344c7058a79004629b44d28a77026e29d453f809f067e008450e8044804329dc1418df517fe029c04883f31826017c0428c830156137c005815500c2004c6dc8a6d193229bc539828914fe3a7c53e8cd3008600c401d817f027202340f98020813f005471b8a77004629b453f80830326344c7058a79050626946fa813714e629d41448a7d02ee06cc0188045812e01a43d0864f0142042c07c403197fe029c04883f31826017c0428c830156137c005815500c2004c6dc8c991d3e010c00c803a802b29fc53e801515ea0e4200ac09107e6020c6898a7900460114021801511d2290c47285bd14fe064c64c813714e629d41448e9f14fa2ffc6dc83831d0e29dc1418e0b1bea029c609805f010a320c055800b09be055402a8013013a0e940a3859f0366048c00c809f099a) (ReplayFast.packedGroup 5 0x4e4081801c800329fc53e813701b629ec09b8a75001a29f453f83c514e6019453689a514f2000400187a10c9e001c0e340038b7e29dc09b8a7d002a29fc00683c514ea29cc0328a6d14f20a0c6fa8e0b012200045ff80a707e6304c02f8085190602ac005829b19a602cc0a880bf02aa01840098db90006325c03b809d074a38dc21c813b05123a7c004800514f10026689808d099a131c70a842d030a0d24023814304de0d3a003ca6d0a8214f43d08a77086212cc0cf81148007024409b8a7d002a29fc00683c514ee29d4539806514da29e400087bb032604944d282b500120424076800f003e08a4221843d03ce0e341f3838903ee0cec19f804102a6053c1fd836f08060b6c30f8171038a03344618100800304dc53e801514fe00341e28a7714ea29cc0328a6d14f2064c09289a5056a29bc004810901da003c1148443087a0e34544839d071216fc04a81af0182000c0508a1d00d2000405b4003801a29cc53a82b5026e29f453f83c514de03b42218015001e29dc0328a6d03260494004810904520f9c21e8a89073a024453c81f7008236e41c68389012a06bc1b085bf17fe029c1f98c1300be021464180ab0016344c26f81551d0e32641418e0b1bea38dc1448e9f0086015400981fd013a0e9421c84810692000c74f8a73001a04dc53a8a7d14de3a1c00a8e3714ee29fc1e2806514da29e41418df51c162ffc053809107e6304c02f8085190602ac00580091a26137c0aa804300aa004c0fe809d074a10e4240834919a60ad40c9812501da10f4007810904520e342218a89073a0e2404a81af009203cc1fb80c3002e0d8419f83e71932167c23282890c32187c1cd80cd007a230c039802b0072075c0a28255038600bc0f981871c2a01bc003400386de04ac2018171038612d41d180191b4609bc2668003014a0d4200fca7f14fa00341e28193024a29cc09b8a75056a03b421e800f00120424114844315120e742df83e714f2167c01f81c0802b29f453f8015026e036a00aca7b026e29f453a800d14fe0f14539806514da29e42de80150706007a00aca7d14fe005409b80da802b29e4483859f001a29cc09b8a7514fa29fc1e28a6f056a29dc093810901da110c21e800f032604f4114838307ce2a24091839d01ea1132006ca7d14fe003409b80da801f0934268839f00f9003653d85bf001a269453b80150cf2024453c87bb14fe09d4007833f0042287405087a1012e07cc1db81ef0a7a031412c87e1004500860138d13004238dc0488a7714f2003c70580150f7609d40068db9050637d409b8a7314ea0a245ff80a707e6304c02f80851d3e334c07e805d09be))) (q (q (ReplayFast.packedGroup 4 0xd7c10081b301ae03dc057810706ea14042018199026204bc15c4003801229dc0038003012229b403489a50cf21e8432782ad0dca1ba400b87b50b76004412c80190b2a185c17e80e106da07e447c8014803329b43d08a77143a021a00bca7314ea0a2400380091b4636e45ff80a701220fcc609805f010a00041ff800314da0a6c641815101a211ec53b828300160c841928df509c2039453f8a710342003c71b8ce91d3e29f468984f9020a382c1d9803b074a131c01a8439192e04ec12184051d0e02243bc81fa802b2444545400f94fa29fc0008a7109aa068427c8383012a024c1af82f4801b29b44d286790825002653f800114e2068453e84d509f205ba003c00514fe13e453f800114e2063453e84d502de29dc1418df517fe029c04883f31826017c04283ff001633a4669837d0432142c0aa8d1308da015474f8a7314ea36e4144809d01ce002406c805908fe001c26a839080132ffc053809107e6304c02f808500020ffc0058ce919a60df453882190a160554689846d00aa29fc0c68a7d09aa05bc53b82831bea36e404e80e714e629d414480031d3e29b4641829b02a20434003800114e229fc53e84d50721001e71b8e0b0075000e53a8a7f000229c453e8a6f00ea000c1e683fa8007024c5388a6f0486068453e847500ea) (ReplayFast.packedGroup 3 0x29dc53881a103660cfc53c8a7b09aa0bdc12a81f3000e334c10c8ce907e6001464b827f04dd00261a78129008e03c40a1400794da19e453b87a10c9e00340bc80a900d6165430b81fb11f223dc2f080810dd20bf400a81de800b29c40c68a7d048601d4093840507f603741f7400394f229ec0028003001e38dc6dc8a7314ea0a245ff80a701220fcc609805f010a00041ff800b0012368c190832514ee0a0c6fa8a7114fe3a7c53e8d1309f2137c705847b002613841d284390276001c1218c9701a600441a480eb029600e407f811b0036041474383b309361312008c4811d0d001e27c8a7103420acc26a8093012a)) (q (ReplayFast.packedGroup 2 0x29c04883f31826017c04283ff19d2002c74f8a7314f2382c1418a751b720a240328a6d190629ec743829b02a2026c0f980d102aa0184009800719a608640028059192e13b413f809d099a0e9426381471c2a14342408349001229fc00184f714fa0f145398a7500ca320c0488c1317fe00040168a6d0536) (ReplayFast.packedGroup 1 0x45800314fe13d40028a7d14fe000c1e2800114e21354212400594fa29fc0008a7109aa000c1e281a109ee0bdc12a8a7703660cfc0168df517fe)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408400000500000000000a000000000000010084000000820000008000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408400000500000000000a000000000000010084000000820000008000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408400000500000000000a000000000000010084000000820000008000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [27, 53, 59, 86, 91, 100, 157, 159, 204, 206, 230, 235, 242] 0x408400000500000000000a000000000000010084000000820000008000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ false
    have hv : Q7.OrbitH7.ext p d 13 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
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
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
