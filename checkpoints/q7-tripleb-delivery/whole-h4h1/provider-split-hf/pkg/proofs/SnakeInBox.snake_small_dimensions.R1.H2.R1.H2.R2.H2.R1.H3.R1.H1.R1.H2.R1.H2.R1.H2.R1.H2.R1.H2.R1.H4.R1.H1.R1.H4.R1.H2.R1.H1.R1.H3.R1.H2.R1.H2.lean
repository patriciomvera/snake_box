import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f62ec5989b)) (.fork (leaf 0xfe17c2781f) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1e234467891)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1762b45588b) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ce35c638c3)) (.fork (leaf 0xf21a433865) (leaf 0xc658523e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1be27c4d897) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b03806c8d61a83204c058)) (.fork (leaf 0xfa1ec3985b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762d459893) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17e2dc5789f)) (.fork (leaf 0xea1b434865) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1ae2644b893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ea1d439835) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x20238460881)) (.fork (leaf 0x15e29c4782f) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da3346288d)) (.fork (leaf 0xda1ac3282d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1e634c59873)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e63ac738e3)) (.fork (leaf 0x15224444809) (leaf 0x1328b4))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xbe16c2784b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 108 [107, 106, 112, 100, 76, 44] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xe619431843) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1a22c448889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e635c69893)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1622b45288d) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d61b435863) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1de39c5786f)) (.fork (leaf 0x1822844f899) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023846f8d1)) (.fork (leaf 0x1021fc3785f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x7e0dc17827)) (.fork (leaf 0x17a2e45a835) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1aa324628c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1722644a889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b235c6a859)) (.fork (leaf 0xee1cc33837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2402803004003004)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1bc3382f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19a2b44680d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1722dc54839) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x14224447889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e234466851)) (.fork (leaf 0xee1cc31833) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023e4748d9)) (.fork (leaf 0x1762bc5582b) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1d232463889)) (.fork (leaf 0xf21a432849) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1be27c4781f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x10c17b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x19631c61883)) (.fork (leaf 0xda19422825) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1de3ac658ab)) (.fork (leaf 0x16e27c4b817) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be35c63857)) (.fork (leaf 0x1ea1d432835) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe214427849) (leaf 0x5d03a)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21bc2782f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1da39471865)) (.fork (leaf 0x15623c45883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xf61cc35863)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe61ac31823) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c64869)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b235462895)) (.fork (leaf 0xf21d439835) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d633c6584b)) (.fork (leaf 0xd618c2582b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3cc59873)) (.fork (leaf 0x15629c51883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1e639c728e3)) (.fork (leaf 0x20220430841) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xea1cc1a833)) (.fork (leaf 0x17a2d452835) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1aa33462845)) (.fork (leaf 0x1ce1dc34867) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021e43b839) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12222408809)) (.fork (leaf 0x1622b448831) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c2344678cd)) (.fork (leaf 0x108a0f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1722c454889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de3a473867)) (.fork (leaf 0x19e27c4888f) (leaf 0x110619430))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1722d44c839) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1021842f821) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de39c638a7)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1a233464851)) (.fork (leaf 0x1e61d439863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1762bc558a3) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1101c7)) (.fork (leaf 0xe21a433849) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13e25c4781f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba3546685d)) (.fork (leaf 0xf61cc3585b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762dc598a3) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2023045e8b1)) (.fork (leaf 0xd219422825) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1da3ac658ab)) (.fork (leaf 0x16e27c4b893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1be35c69857)) (.fork (leaf 0xfa1d432835) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x87)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x124818))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e639c718c3)) (.fork (leaf 0x1922a444809) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x20238440861)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd619c31823) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1a625c49883) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x129822))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x110a1f)) (.fork (leaf 0x15a2944682d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61bc35863) (leaf 0x122814))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844f891) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023846c8a1)) (.fork (leaf 0x2022043c871) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722d44a835) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1aa334648c5)) (.fork (leaf 0xee1bc34867) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b22e44c889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b235c64859)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc48831) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1d22a453889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1d239c718a7)) (.fork (leaf 0x10f18d) (leaf 0x134838))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1da394568a5)) (.fork (leaf 0x1822e45a899) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xce19431823) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16224446889) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61ec39863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x10914b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d234464889)) (.fork (leaf 0xf61bc3686b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1de3ac678af)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021fc3d86f) (leaf 0x130830))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x7a0d416825)) (.fork (leaf 0x16a2cc52895) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c632c61883)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d638c658ab)) (.fork (leaf 0x1422644b889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21dc2b837) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe214427811) (leaf 0x72064)) (.fork (leaf 0x1622bc56891) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12589a))) (.fork (.fork (leaf 0x10c145) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822e45b8a9) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ca1b432863) (leaf 0x11a804))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xea1cc32855) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x2023fc60881)) (.fork (leaf 0x1622bc4782f) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a23346288d)) (.fork (leaf 0x1d61ac2582b) (leaf 0x123816))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1f63cc69873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1d6394718c3)) (.fork (leaf 0x14624c41803) (leaf 0x106605262))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x20230440841)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ce1dc33847) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1be2844f89b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235464859)) (.fork (leaf 0x1021e434839) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021c437851) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762bc568ab) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d239c63867)) (.fork (leaf 0x19e2bc4788b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x17e2ec578ab)) (.fork (leaf 0x17a2ec5589b) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1021842f859) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61d439863) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762b45582b) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ce33c63847)) (.fork (leaf 0xd219c32829) (leaf 0xc758723e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13e26c4781f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xea1541a815)) (.fork (leaf 0x1e62d4598a3) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2023045f8b1)) (.fork (leaf 0xda1a432825) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b235c63897)) (.fork (leaf 0xf21d432835) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x85)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21b43282d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d639c718a3)) (.fork (leaf 0x15226444809) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0xe61ac33863) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1d239c728a9)) (.fork (leaf 0x13625449883) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x10f1d3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1da2f4568a5) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x19e3346584b)) (.fork (leaf 0x1d61b43584b) (leaf 0xced96242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023c4778e9)) (.fork (leaf 0x14227c4c821) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023846e8d1)) (.fork (leaf 0x2022043f871) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x620bc1682b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1722844c889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c23646b859)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822c457891) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1de1bc3384f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1622a453889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1722dc4c839) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe619c32863) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1a224447889) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61dc39833) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d62bc5582b) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b232462889)) (.fork (leaf 0x1d21a432849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c237c6789f)) (.fork (leaf 0x1021f43d86d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1c631c61883)) (.fork (leaf 0x1ca1d432825) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1de3ac5586b)) (.fork (leaf 0x110197) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf21dc39857) (leaf 0x12c828))) (.fork (.fork (leaf 0xc214427811) (leaf 0x6704e)) (.fork (leaf 0x1622bc568a9) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1de3446784f)) (.fork (leaf 0xde1ac3382f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ea3a472865)) (.fork (leaf 0x15626c45883) (leaf 0x133836))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x2023e440879)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xd219431845) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3544a855)) (.fork (leaf 0xfa1d439855) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023fc78881)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da344668cb)) (.fork (leaf 0x1d61ac3182b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1c62ac51883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ce394718a3)) (.fork (leaf 0x14622c41803) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1722d41c835)) (.fork (leaf 0x1ea2f45a835) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x14227c4d897) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c23646a859)) (.fork (leaf 0x1021e43a859) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x15222414809)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1a233c66891)) (.fork (leaf 0x1021c43786d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1d22e454889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3a473867)) (.fork (leaf 0x15e27c4788b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1021842c851) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee39c63867)) (.fork (leaf 0x11018f) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c234466851)) (.fork (leaf 0xf61dc39833) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1762bc5588b) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a232463889)) (.fork (leaf 0xe21a432829) (leaf 0x120810))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x10e1dd)) (.fork (leaf 0x1f61ec3585b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xee15c1b817)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xea1b432845) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ee35c69857)) (.fork (leaf 0xea1942a835) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x5602c)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21bc3582f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2b452825) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e63ac718c3)) (.fork (leaf 0x13623445883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xde1ac33863)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe619c31823) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1a626c49883) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf21d439865) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1f63d479873)) (.fork (leaf 0x1822844f821) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x20220438861) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1622bc1882f)) (.fork (leaf 0x17a2d452895) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ca354648c5)) (.fork (leaf 0xde1a433827) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x17627c4d893) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1f23646b859)) (.fork (leaf 0x1021e43b869) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x14620c11803)) (.fork (leaf 0x1622b454831) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x12689c))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1722a452889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1de3a4738c7)) (.fork (leaf 0x15e2444788b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1722d454839) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xd619431843) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16228448889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e635469893)) (.fork (leaf 0x1e61cc31833) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf61b435863) (leaf 0x121892))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1de39c678af)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021fc3b86f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x15a29416825)) (.fork (leaf 0x17a2e45a895) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1b22644b889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1dc39857) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2102202402803004)) (.fork (leaf 0x1622bc56831) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1de37c6784f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19a2b44688b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822e45b839) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ca19431845) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1d239464869)) (.fork (leaf 0x13e2644b893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ea1d439865) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x2023f460881)) (.fork (leaf 0x1de2fc578a7) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba3446688d)) (.fork (leaf 0xe21b43582d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e638c69873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1e6394718c3)) (.fork (leaf 0x18628c41803) (leaf 0x107607262))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xbe15c27847)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17e2844f88f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23646a859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1a233c64851)) (.fork (leaf 0x1021c436869) (leaf 0x12781e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1762b4558a3) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee39c718c7)) (.fork (leaf 0x15e27c4780f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x17e2ec5589b) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f62ec5589b)) (.fork (leaf 0x10aa13) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ce38c53867)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1a233c48851)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1ce35c678c7)) (.fork (leaf 0xd219c32849) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13e26c4b81f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1101d9)) (.fork (leaf 0xfa1ec3585b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xba1540e815)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2023045f8b9)) (.fork (leaf 0xda1a432845) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16e27c4c897) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21d432855) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x5)) (.fork (leaf 0x1de2bc5382f) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1da3746688d)) (.fork (leaf 0xfa1b43582d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d639c718c3)) (.fork (leaf 0x19224444809) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xde1ac2784b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe619431823) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239c728c9)) (.fork (leaf 0x340580a012223846010) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1f63cc7587b)) (.fork (leaf 0x17a2b45288d) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x19e3346588b)) (.fork (leaf 0x1d61ec3686b) (leaf 0xce595242))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de33c5786f)) (.fork (leaf 0x1c22844f899) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023846f8a1)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xde19c17827)) (.fork (leaf 0x1722d452895) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1aa334628c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b22644a889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c23646b899)) (.fork (leaf 0xee1cc2b837) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x640a813024043084)) (.fork (leaf 0x1622bc54831) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde19c2782f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ce2dc53827) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f22e45b899) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd619c32863) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16224447889) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a233448851)) (.fork (leaf 0x1e61dc39863) (leaf 0x128820))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023e4748b9)) (.fork (leaf 0x1d62bc5588b) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a232462889)) (.fork (leaf 0x1d21e434865) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1de3ac738af)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021f43d875) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1e62dc59893) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1a631c61883)) (.fork (leaf 0x1ca1b432845) (leaf 0xba56d236))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1de3ac6586b)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be35c4b857)) (.fork (leaf 0xf21dc39867) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x6604c)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1a233c6388f)) (.fork (leaf 0xde1ac3384f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ca38c62865)) (.fork (leaf 0x19623c45883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x2023c440871)) (.fork (leaf 0x1722dc5a899) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xda1a432863) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1d239c54869)) (.fork (leaf 0x1aa2644a893) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3746a895)) (.fork (leaf 0xfa1d439865) (leaf 0xeadce252))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x2023fc7e881)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a2334658c5)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f63dc79873)) (.fork (leaf 0x1c629c51883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1ce394718c3)) (.fork (leaf 0x12622c41803) (leaf 0x105603262))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xee1cc1b833)) (.fork (leaf 0x17a2d44a835) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ca33462845)) (.fork (leaf 0x1ce1bc33863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e23b4758ad)) (.fork (leaf 0x10f19b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1c23646a899)) (.fork (leaf 0x1021e43a869) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1322240c809)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e2344678cd)) (.fork (leaf 0x10a16f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1d22c454889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x19e2bc4888f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1622bc568ab)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1021842e859) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1de39c53867)) (.fork (leaf 0x10d18f) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1c234466891)) (.fork (leaf 0xf61dc39863) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1d62bc558a3) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x19231c62889)) (.fork (leaf 0xf21a433849) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x17e27c4b81f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x1f61ec3985b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762dc59893) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2023045e8a1)) (.fork (leaf 0x1ca1a432845) (leaf 0xb8569236))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ae34c63857)) (.fork (leaf 0xfa1d42a835) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x4f01e)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x10a16d) (leaf 0x124898))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e639c718a3)) (.fork (leaf 0x11e23445883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xea1cc32863)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe619c31843) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e23a473869)) (.fork (leaf 0x16626c49883) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ea35469855)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1298a2))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1da2f45688d) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d63346584b)) (.fork (leaf 0xf61bc3582b) (leaf 0x122894))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227c48821) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x202384688a1)) (.fork (leaf 0x2022043c841) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1622b41882d)) (.fork (leaf 0x1ea2e45a835) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ca334648c5)) (.fork (leaf 0xde1a433847) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1f23646b899)) (.fork (leaf 0x106a0b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12620c09803)) (.fork (leaf 0x1822c4568a9) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1de1bc2782f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1622a452889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13e2444788b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe61ac32863) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1a224446889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61ec39833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1d236464889)) (.fork (leaf 0x1d61bc3686b) (leaf 0x121812))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xda19416825)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c634c61883)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1722644b889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1dc39867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x79072)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x19e31c4784f)) (.fork (leaf 0xde1ac2782f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19a2444688b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1da3345688d)) (.fork (leaf 0x1822e45b899) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17e2ec5783f)) (.fork (leaf 0xca18c22825) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xea1cc32835) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x2023f478881)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da374688cd)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x123896))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f63cc59873)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d6394718a3)) (.fork (leaf 0x18624c41803) (leaf 0x106e06262))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xea1942a845)) (.fork (leaf 0x17e2dc53897) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce19c23827) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1be2844f897) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646a899)) (.fork (leaf 0x1021e42c839) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16e2d4598a3) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021c437831) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d62bc568ab) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1021842f851) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3bc73867)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d62b45588b) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1d21a433865) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da394668ad)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62d459893) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2023045e8b9)) (.fork (leaf 0xea1a432825) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1be35c69897)) (.fork (leaf 0xf21d42a835) (leaf 0x12b826))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1b43282d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d639c71863)) (.fork (leaf 0x19226444809) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x10e1bd)) (.fork (leaf 0xd619c31843) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1d239c72869)) (.fork (leaf 0x13625c49883) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x10ea1b)) (.fork (leaf 0x17a2b45282d) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1d6334658c3)) (.fork (leaf 0xde1ac3184b) (leaf 0xcf597242))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023c4748d1)) (.fork (leaf 0x1822844f891) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023846c8d1)) (.fork (leaf 0x2022043f841) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xda1ac1682b)) (.fork (leaf 0x1722d452835) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ca354628c3)) (.fork (leaf 0xde1a433863) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1b22844c889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f23646b8c9)) (.fork (leaf 0xee19c2b837) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e22c457891) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1de1bc3382f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1722a453889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1d239c718c7)) (.fork (leaf 0x10e18d) (leaf 0x10e615428))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f22e45b839) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xce19431843) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x14224446889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf61cc31833) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b234464889)) (.fork (leaf 0x1d21a432829) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x14227c1081f)) (.fork (leaf 0x1e62ec59893) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a632c61883)) (.fork (leaf 0x1ca19422825) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13225c4a889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21dc39837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x6a054)) (.fork (leaf 0x1822c4578ad) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1be33c6584f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12581a))) (.fork (.fork (leaf 0x107145) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19626c45883) (leaf 0x10c611266))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x2023f44087d)) (.fork (leaf 0x1722dc5a839) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17e2ec5789f)) (.fork (leaf 0xda19431845) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1aa25449815) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1d439835) (leaf 0x12a824))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2023fc70881)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d61ec3582b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ee3cc59873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1e63ac728e3)) (.fork (leaf 0x18622c41803) (leaf 0x105e04406))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1da3ac728cd)) (.fork (leaf 0x14227c4d88f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021e434859) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x19222424809)) (.fork (leaf 0x10e1b1) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a233c66851)) (.fork (leaf 0x1021c437869) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239c638a7)) (.fork (leaf 0x19e27c4788b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1021842c821) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ce31c53867)) (.fork (leaf 0x12223c46889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1e234466891)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b232463889)) (.fork (leaf 0x1d21c434865) (leaf 0x120890))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17e27c4781f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x10f1dd)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762dc59833) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1a631461883)) (.fork (leaf 0x1ca1d436865) (leaf 0xb956b236))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1ea1d432855) (leaf 0xf15db256))) (.fork (.fork (leaf 0xc214427849) (leaf 0x5702e)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21bc3384f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e63ac718a3)) (.fork (leaf 0x13623c45883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xee1cc33863)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe61ac31843) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23a473869)) (.fork (leaf 0x1a62cc49883) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba3646a895)) (.fork (leaf 0xf21d439855) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1c22844f821) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1d639c728e3)) (.fork (leaf 0x20220438841) (leaf 0x131832))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x720dc1a833)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ce1bc34867) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23b4758e5)) (.fork (leaf 0x17627c4d88b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021e43b859) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x18620c21803)) (.fork (leaf 0x1822c456831) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a233c668c9)) (.fork (leaf 0x10616f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d22a452889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1de3a4738a7)) (.fork (leaf 0x15e27c4888f) (leaf 0x110619268))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1de39c578a7)) (.fork (leaf 0x1f22e45a899) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17a2ec5683d)) (.fork (leaf 0xd619431823) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1a228448889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e635c698c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x19e334658c3)) (.fork (leaf 0xda1ac3184b) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de39c6786f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xea1941a825)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x19a324628c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11d80a))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1d632c5586b)) (.fork (leaf 0x1422644a889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1b235c6a899)) (.fork (leaf 0xee1cc33857) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x610a212422843084)) (.fork (leaf 0x1822c4578a9) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1de33c4784f)) (.fork (leaf 0xfe1bc3384f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19a2b44888d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1ca19431825) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1d239454869)) (.fork (leaf 0x16e2644b893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xea1cc2a835) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023e460881)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1da3446688d)) (.fork (leaf 0xfa1b435865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1e638c59873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e6394718a3)) (.fork (leaf 0x13224444809) (leaf 0x10760740c))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xde19c27847)) (.fork (leaf 0x16e29c4b837) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ce33c638c3)) (.fork (leaf 0xe21a433865) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1ec3986b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xde13c1780f)) (.fork (leaf 0x1762d4598a3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c234467891)) (.fork (leaf 0x1021c436851) (leaf 0x12789e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d62b4558a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee39c71867)) (.fork (leaf 0x19e27c4780f) (leaf 0x13583a))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f2a23ac87316b111ce114852488e314fc2924455961611521b6c36b17760db2237cf77090e3de2236cfbd0a9e3efa235c96b16cd11a67e682b91f9d119e3cb879504b1115637087c0887b248422a42638dc6098c21e4465964627045354455923e09620fbc1f7169d114622f8bbb08c1111e4378ad913b111165a8870288831e3458087c0887f1e345ad416d82da1b345ac443d8f1a10d221dc52316b510d658187c088631b7c12c442f873a0e6412e442983e22d3a213c9c913960962212c8f511de098220fc95b12be098220ec12102460972207c91512320962206cfef1ffd0bfe17f8e4a88170bfc724440985fe391a203c2ff1c89101617f8e42821b04346b043ff821a357a1fac10d1ab90fc60868d5a87cb04346ac42bf857e354a1efc2bf1aa10f3e15f8d4e878f0afc6a643bf857e352a160c2c11a690ef61608d3287770b0469843b9858234ba1c3c2c11a590e1617e8cd287070bf4668438185fa333a1bfc2fd19990df61758cb085eb0bd4650437985ea327a17bc2f719250c0617b8c9085b3320c18082d918e90dde1808c7086e72d2430243719692180a199cb450bc9028e5a380a2865f2d2c04f83f902250c661778342862f1a9c3548b6686232d644358a2313b90c264358a2311390c1608b8b4a8607397472f82f085ff38fc0008e4085f31f3c3e887d30faa0984485890f16cd0bce1ed83c885db07b45a742df95262d3c02542d580f601ca161c9cd139e0962160cd29052e34aa15fcd470dc635220cacd37173a34e2086cd550566355a07dccfd01f633fa005c00b1a1e33f467f819500160bec17e8d0f021a330c6698ce5001634446768cf6832b335c5ca8cd8821b33fc67e8cb9171632ea005c303021a0bf466a82fb198e0be465b82f5194e065416082c305aa0b7c15f800b1ffa3fec61b400b8016311215fc2bf18a50b7e1768c5c85ab0b7c63542c385aa31ea160c2c1191506561798c98821b0bf417d82eb05ea0bdc6748ceb19ae33646698cc3198a32e465d8cb31942324c08682d9058631cc63a8c6f18c60654630410d990631f463f810d05fd0c0e6768cfa86030c0462f826d18c10c061618c6285ff19fc5a542fd99920a8466542fb85d60be465a42eb85f60bf417582d9058632146438c7f18e631d46378c630326318217ec2f719290bee17a8ca285f30be417b82f3192d0be617a8ca485ef32340018c8e85eb326c14a8c9c85e70b041758c8885830b541608c7885ab0b7c16a8c6885bf0bb416f8c5a85db0bb41798ffb1ff230d2179c00b18850bb615f8c5085d70b0416c8c7685830b541608c6685ab0b7c16a8c5885bf0b7c1758ff91fee30ca175c00b18810b7e15f8c4e85b30b041618c6485830b541608c5685ab0b5416c8ff71fea30c216cc00b187d0b5615f8c4c85870b0462a82c305aa3fcc7f88c2c85ab002c61d42c3857e3122160c2c105863fd47f98c2e8587002c61e42c198960afe5a38c4680172d0c61c400980122f6400542bd80122f5c00542b980122f5400542b780122f4c00542b580122f24005400780122ee40054005800a2ddc00342b3800a2dd400342a1800a2dcc0034003800a2dc4003400180022dbc001429780022db4001429580022dac001426d80022da4001426196922d145b1425d968e2d0c5b04259968a2d245af424b96862d1c5ae423980162cf400442379356002a119c9a90015088e4d2800a843f268c005421d9132001a10dc897000d085e4498006842b2234003421390b6000a106c857000507ae429800283cf213c00141e58dea001a0f1c6e7000d0786334800683bb198c00341db8cc2001a0ecc65d000d075632d8006839b195c00341bd8c5a000a0dbc62b000506d631480028367189c00141b18c3e001a0d6c61b000d06a630b8006834f1854003419b8c22001a0ccc60f000d065e2e88002832b173400141938b96000a0c8c0070b9200120c7c0070b8e00120c6c0070b8a00120c5c0070b8200120c4c0070b7e00120c3c0030b7a00020c2c0030b7600020bbc0030b7200020b9c0030b6e00020b8c0030b6600020b7c0090b56002a0afc0090b52002a0acc59d0011055e2cd800882a31664004414f8b2a00220a6c5930011052e2bc8008829315dc00441478aea00220a2c5730011050e2b88008828315b4004413f89f60022098c4f7001104be27a8008821710340044107860a0012082c30300090406180800481ff0bfc00240fd85fa0012073c2fb0009034e17c800481770bdc00240b985ea001205bc2f3000902d6161800081670b0400040b1857e0002057c2bd000102b615b80088157066c00240a983320012045c197000901c60ca800480df064c002406d83220012034c18d0009019e0c5800480cb0534000406382920002030c1450001017e09f800080bb02ec002405b8172001202cc0b70009015e05a800480ab02cc002405381620012026c0af0009011e0568004808b02ac00240418152001201ec071000100ee0378000806701b4000402f80ce0012016c063000900ae03080048053017c002402780ba0012012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x15dc74243f187e20fd41818e6687eb15e473a43f18aee3a0a1e7c3cf07e20c0c73243f18af239ca1e7c5771d010f1e1e383cf0606398a1e7c5791ce10f1e2bb8e7e85ff0bfc1e385991c5d0f1e2bd8e3c8773102c1dc85991c590ee62bd8e3a86ff10241bf85991c550dfe2bd8e3886f3101c1bc85991c510de62bd8e3686ef0ddc1fa80c51a7e0f3a1bbc56f1ad50c0618083f1078e0ee469e43018ade35a20f8c37f03e215c41bc830106ee15f22d4c3d70b5117ce14a86330c61106614a86370c6101ce14a807900e5054e14b841902ba054a27ec295017e026403944f784e6058c27e84f68be30a5404e807289eb0a5427a45ef852a01ec03942ad85560ab2184c005061107161c98b8907190676159848502f607ec0b2819c83872d340e18b990389148e2918b5a822f045c08d445188a22d6205ec2a10179147e28f8b5a8a5314a45ad4007800e21321b3c36716ad17b6000885c85730ae458a4597800a227215ec2bd0b2d17ae4058b508bd324fc5ab40a38142028a162c0010589179e0508b490ca517964678b528bc723345a9445b88b62d622f0c29702a50da61b48b5686d70dac5ab436f86de2d5a208c2b50821177e15986f68bbb0a54039403184da00c20f9c1f3169d118e2318b5888b311645ac445f88be2d6222ec45d16b111862308b588a030acc0ce42b7856e14020f7c1ef169d07260e48b4c8bb7070c5a6406b800601aa0dfc1bf169917660e28b4c838f071c5a642bb800e0aea2ebc9dd16b117564ef8b588ba727845ac45d1918e2d4a2e7c2bd165517364658b528b972b2c5ad400980122cc22e4cac316b5171e4eb8b588b8b2b245ad45c3958a2d6a08ac1151695044e0898b4a8a4314845ad45c18d322d2a2dfc2950c6116f634e8b4a8b631a4c5a545a38d362d2a1ddc69516950e0634b8b4a85ef00242d1403980722d4c2f08b4c818b0eec0628d1d1a3e34546898ced025233f46818cf105ee335c0658cd8818b0e0467e85b119da33c417b8cd7018a33622ddcb5117f2202a0e0c1c1169916e65ad8b010f1a150a067c0cf019a092a2dbcb4f02f207ec0fb45b59b321d746cd4447888e2d6208cc119169515f62be8c8087030e04683446d88da3f0a2d9c46d1f8116c61c08d088ae315c465641f183e232f22d7cb5710de262449c45ad91922d4a2d5c243173e091a2d4cb5707b62d4c43789408b4f3e7454a8f9e8b4b059c05582448b4337a43eb8dea8b3f3c0c4b08f048b3b37a43ee8dea8b370f5c1e545999c4a0aac71145959bee37a45db8dea8b273acc47b8eb48b1b028404e87c08aff0f0c5c883cc83eb07d45a7447595ae2b4c5b3439b8c9e10d21c4c4db034612ea1c1cb270bcd0aae5a88383055620ec5a74383907e2d2a1bec64f0d250bf623a8b5a85f705ac26742eb806a0702160cb53035206c446242bf8e2e1c6412c416d8e261c2c12c416b82d605b45a6419587123bba08ec6d90fa21f12086cb4b060a2e2408e40fb87360e5c5b240f99d660d7475a400b832a15fc08682bf05ea3514160838306fa002c17582fb05fa34946898d2719ae33b407c8cd71a26034465440f99962331407d8cd919ae34546898cb9197603e433a8b4a81f7334c6608cd119ce33dc07d8d0a86fb0df46708ced19e90e0e676838319ee34340058d268aff15bc6b741959b0636042bf8d71032a35ca2bfc2f51a820f7c1ff83bd8ade35b217ac3bd0afe0e0468682f5070633e22bfcd230702341c67e8cff1a4234545cb8d1287030bd46768cf485ef0b6466e42f585b20df467142d9870215fc2c682f505ee15f416c458d8ae232ba2bfc1f1197d15f62bf857d169631fc2fe8c7c8aff2d3c63f805118f915f663e804f18fd15ee71880071c6515e673580051cd915de73c830f1cf515d679883fb1e6514f67c984cd1f2911b62368fbf044e3ef2236cb5908da3efc29e8fbc88db11b45ad45739fbe0af47f043859fce00247f4438386fa339c1c281f105f6330a1bec3830ae615c41be457383e233022b8cca9011232aa2b7cd6316a21c6a2b6c6e110621f222b5cde9051237aa0f8ccb9014232ea0f6cead1d823acc75a8bc680cf2d3c0f6806703e1159e5ad8adb0efa2b2a2abc987130a2d9a247cf77091e3de22a9cb5913ba30344ef454f926e2d5a2a3c09704b9150e5ad8ac3183a2b2a2a0cbfb14d514f629e8527844e2d6228ac52516b5144e5ad8aff13822b0a288c38b01760e3a27fc9b913760962113cadd0a822d6a112c225044e092a27ecb85048913ee5a681a309f32d340b181fb038d13de1398163048d13d611380728907120c242825c89e712f42618b6489df2424489826089db27645ac44e584ea097226ec08701d9135e7bb8a271ef1134e4bc897f04c1133e1208b81048913365408b5288db3ef47df846d15c22d5a25fcb5110661e3440544b9974207ca25bc43d158512d64e289c304b112ce45388c68963367c6da42799bd209e46f544af97ba1a7208dc11b1695121e20a848689572d4c0f3820d118d12a62498b64894f2d3c0fb8ba3085112967d382b71f511286781839f1e09045e5a58b87022d028605086511695127e76a8eea89373cf415a8f3e89173f242454499935e148c29d8b5888d311a47e9448b88d23f421b6c36d16ad12265108a1f16cd121e29c852888eb14a45d8851e85a30b4423a44798fa2) (ReplayFast.packedGroup 6 0x1354535474b85ca0e640e241299a2a04a4689474990ca13b23a3c2ef07ce0e4a0cdc5c1033616c225dc4d509751c1653b87048b5b0b2c39e42178b5a085c2e8473d85d20b12166cb59059a13b453b8b528123024403a452b8aaa14b429546a38d461a845b3473986161cde1f3857e8e6b02a412e46cd9da23ba477d86cc8e672c0434f473186a60972397c5610a55023e04780748e5b3dc431b86bf0e573dfc7c0846f1ece3daa393c0870df508466cc82111b351c966f487e11bd51c8e2da8d87078d1c867718ef71e151c7e32487c085b333b416c440d826a0aea0f8c40d007207c238dce911d4d00a6078802901d91c4e5ab8081073a0db2386cd990406366a1d7cf03075e3c12385cb4d04ba197401b869a8e133d6c7b547078fca0982382cb5914fe13343778b4c8dff02843e046cf81421b3a37ecdc11b911bee0b4823e8def14ec29546f5939a1baa379cde90fca37aa269cf0309a63c12378c4c5056d1bbe0b4846083c71f1c0f187c08ddb1f2c3f0823c8dd7218c2f646e9861a0c1c1254093812602f2372c6e504b11b9e72682d11c9d1b96000824a8dbb3c9418a8f268903393432b8e4e88ff120423f46cd8c4e19543148f1d0c56101c36646d78f9e1b5a34fc7d10d3d04ce68a8d13026604e412e46db841e0ada36bc7d516cd1b5677d8f0e80eb01d42ee46d39e1e3c72024c049006104c60988b648da3140412e46cf8dc61f02366c62f1ea21afc362cf5f1ede3dfa361c64f16951b061f7857e8d7f18e42b884690c020ef424583fe88ff11fc5b246bd8fa609821e2c3c917820f1235dcdc91bb91ae62d68c090b991ade31a85be8d6b1f4c32387c6870316f45f183808d672d4c53b86b190de06b62e881ad0bc91aa65ac8a77135e1a1a1c4c4c10711154632585be8a4f1544293468796b219fc34345af96ae2bbc2d746a7818e0324125469f8db21f2234eca7114d51a6e5a685db1736072234ccb57059e0e641b74697827a04ec5b2469597ea17aa030c4f5044a092c030823e89bb00d426e469384960894347469182b605fc2f044f5818e13d2347c15b0d1b067c2f04689856610ba23cc6d908f11a1e5ac85d30baa21ac36482608d0b190c3e986818f962fc43e34205840a082c217467f94462894130463d8c7a17ca25ccb4f097210a226ec29109b919f614f82a716c919ee5ab86650cba02041b64031806a03240d08030890f121c5ad467982ca071a33bc231045e092a335cb5b0a7608ac290466985960b12333c82d102617aa332c1fb03fe10ba14ec29d0bd5198e0be85e08cc310b4215824a8cbf072432ec1fb03fe097232dc08706cd13d604e807909e90f7633685be862b0f744c48b5686270c4c18a824a8cb326f44df82588caf21c45a946559e1e3c442508ef71db23b8a329cb510df1020e0418651850e08f2077c0f5170603ba322c08101e118ee76f8ef88bff3b7c77945fb9d723b322fcce8d1d4515ee7468ea88aef15ec2bb45f79bde380a2facdef1c1116662788dd88afb37146ec45799b8a377a252c4a51b690e1e1c38d908ae735dc6c84405870e362a1e3cd771b150de618185991d750c0e18185791d490c0e1818379078e101472a430386063a3a1bcc57306f217fc70d45738ade17ec702456f8a7a17e46f8453d89e217dc6ed44f189e217d46e344f1894a15f46db44a587ca15bc6d043e5870e0f946c642d5852a0b521c3c3bf070e35e2131c0a10556098a201cb2913050c06594865485632c9c3bb42af85620aba053c403014d0b5e27882d685b30b6468183010ae6346a1dfc2d9077e14f4682446d894a11b22bac57508d9180e25286028c7315d430146379eea3e12319cf731f0918c67ba8f828c5f3dcc7c1462d9ea63d92315cf531ec518a679084088c4f3c0478a46259dfe3c52311cf011e25188677f8f128c3f3b54776461d9d5e3b1230dceb11d8918667588ec68c2f0fd474c42ff9c1e0bfa30ace1105fd184e6f38dfa8c2337946fd460f9bce37f2306cdbd1ba118266df8dd28017002c6d64607801636aa16cc60705b2337a303ccdb19e50e167eb838487ff3f541c243df9fae3f6a1decfd51fb503160628d9486ef03146c9400b818a002c6cb42f586ee35ea062c607077a0ffc1ef80c505ea350a303c3771afd18161bb8d7c870b3f641c244699f9611a2236cfbb08d9180e7dc846c8b673edc2d946019f6a16ca252cf91094915d67c784a48ae33e2c2b8440b9f12102a204cf2f0811101e796840689373cac24d85751e6d126e24d8f428b333a842bcc3031d150fd672d83f487e339641f843cf9cae0f3a2bbce53078d0c0e20285770af239441818e608af315e473745778aee39f217fce2105fd0ee670f83b886ff38741bf457b9c320de2202c5ff080a15ec70b85991c4d15ee2bd8e348bff38042fdcded0bf3375c2fbcdc30beb36cc2becd9d0adf36241f2c3871ae90efe68c8300870f15cc2b783e5077e34ec68b83868adf15bc6b345739a0214f666d8cee83e331bc0f8440d98da07c21c2c40d070a15cc7f24385870a3fb2206c40d0a7a15cc7f1453d870a3faa252c4a51f4a14f47cd44a5894a3eba2b8c5711f4614f47cc4571894a3eb2205c40b1f4214f47cb440b894a3eaa204c4090aea3cea204c49b1e8d101e20385751e71101e24d8f4487eb0fd420383031cd1101e2bc8e7687eb))) (q (ReplayFast.packedGroup 6 0x2b3a05ec25d09ca0214029c053109a213c05e489194d62fda447cee71efe223677d8f6f1e1e2164408488b9ae615cc5a68da31b4a1c346c283c682db2d3c0b645ff893611ae7858f0d0b3e3bbc2ff405192c611aa027c051009e2d2a444c2df05d9221e043823e910b1e8c4224207840e083c217487f9bd20a0c6f548738a4e08fa3d7cb5b0a761482309cae50571183e309860f1bd237ac6f08bb71ba91a265ac8adb09d918ae17383e707150b0e336866f058512067598eb512222d4a113c68716b219fc1138beb15de175c188887304c21a241b74409881212021e7c4090c550dfe1bf83ce86ef0ddc6d3462d818a36a2240c7af0c590fd63d78f6087e30fc424083f51d3521f61f88e9690f30fc474a44079e3e101a275ca9309d62d3a42ac01510a921160c28844904f05dc41347858f0a2d622d6c3070b59196e5ab854d0cb519e633c8b4c8dd7227c37546f5914e1bd2166c2cb0599199e3338b5090ef1e0431a83dc8d23067c34847ff892e1ffa35cc6b916a51a5634a8b5085a70b445a182d28ae715dc2b9487190662d42434c86f14ee1742430cb030b89217e56c8b5a90bb21bc577894290b721bc5a946d38da63d7a42ccf1d080d215e4e389c10a412156330873c90a727045ad48518842108c1254119969604645bd811a8c0b181431545fd87ca1294258870d1b09014602885fd169d213e020804704851ece785849b8f663c6c24d484d80ae0174121405380a60164121484b8f161e2412c40938042007c00c84e501252126010801f02651dee5ac8f551eb63dc431b863908d21d5c24586010ef615c2423c83316951b4e3d78efb0da6101a1adceb306b63ad2422c4ff10ce17b21abceb51d660d5a421ceb3178e3ad241fcb510df120ee5b284d1040210a241cc4d71ed63d5c7ad482f91421334535482b8f8e2fb43e24827881e1ada412c10104b9015611f80550489208e6ea85a11bba37ca410c54d010e09221dfcced077d1b1630b8e0b0c3a0ee424f83f10c423a543028eab0c563b043178ed30c723b9c2348efb0eae3c3c2458f1d0c02101c2b887af0d8907b60f68770839700dc0ff81ca8127107404944e584e6139226ec3d7019213723c9cb5b0ac208a429144358c9a1e4c21a481f9bd237ac2ce87e716cd16566fc85951baa3772392c349177a0d1a379c7250de60982254cf771ef2123c25440c1817e030412547ff892a097451887fe903b3c3c40dcf7f102b3c747b7840710231ebc7af480f96ae0b3c1b4411582262e3c08a480d82d6171a056c0ad16c9202e3c68b03159d0e361c78bbd07190b461688b5286d32d5c1b78b8306d1202607f825c900f20cc3e048058f062b7c56748038f1a2c04567480180060ea412e47ff800609823fdc8810bd91fe656d8ace8fef2d3c0f98b7b03e91fc60ad87ef852208fa3f6c35916c91fae14c823e8e932d44155878d0d2919665ac82590cb21d223f1c9b115fe2b3a3efc9b10fbd16ee2dd85eb055607da022c305008a044a3efcaff087a2b3a110c3d7078906b62f281ad04411f6e5a9886f14ee179435982218436098210ccd991b360864110825c8f9b0fe404f838a80df08fc03782428f7f04940938b648f7b041c12e47bb813a17ba3acc05900a608f21dfc2d9077e04a467e472f8a761cba396c53f06cd1b9e5a7817b03f607ca36ec2b304c11afe3b68bc50f21169e35f85a70e591afe5ac85a71ee218dc3bd86be8d9b169c36e87591d863b4c75e86cc85eb1b9c6c38b4f169a35cc38682f51b1e368a314c5a70d7d15d62d385748c0b1b74314440b8b4e102a24dc6dd093515de37386048adf12042bb43cf89020f3a0f8c6e703e215bc70443f189020fc230bc4810c2d0dde37383768f731b9c17a438783e21b9c1c340c58dce0312181c6e7090207c418145998dce07c42cc453d8dce07c429e437983e21b9c24083791d9910160f886e708091ede0f886e70ade380a252c6e703e212921f2c6e703e20f921dfc6e703e20efa16cc6e703e20b62278c6e703e213c46ef460d80161832304c00b0c1118e62d3863888db169c23646038b4e180a2b8c5a70ae118b63ac862c8c571d6431544078dba101a204c6dd1e4610223d9c7591e9d1ebe3ac8f508caf030c1e980f085a3195c1688b568f5b048c01b80f48f5306042f0402b838200ac0e347a585de0e2a079c0f316f203c2375c87f0dd51e8e48d891d04b11e7607e825c8f372d5c217836c8f3337a41438dea87470e8c1d58b648f2b2d6c3c68b030b911e461eb83c888e72d6c2b184728f0f2d5c1eb836c8e432d5c76d84a10e4112fe5a884bf17e91e164d8867f0ba91dee26b8f7e8eef07c437383e5096212942da8d868ee701fc13a82468e4f153439347719d3e3b0c3b7cea71d0e3a423b6c3d707951da675f8e870bf11d9e2d38f710e5618dc30185710ecb11a4300848b0ead1d8e3e18bff0f811d865488a1110fe0afa38fc8330f161c7a3afc3cd078a0c1c353475d8b162d6c5908b508eab0f9c1c5460794ee29aa005c6e70c0e1d746c2875b0eaa002a3aec37700151d6e3868d708eb33d244e38f4a8dcf34dc0b58d38890312045ab86e716a51b7636e8b528eaf3f741c2475585ea03123a9c16903811d4655e8ab51421121e5ad855f090d1d3e74f8ea68cf307ec33c474d8e261a6412e44e79602270456744d589ce) (q (ReplayFast.packedGroup 6 0x1e663cc80f88dbb25fc36e49fb9d7a256c77149f9849a093c1c549f79d660d4c75a49f38ed2256a4f3c86f11a11b367778de10dfa382c46588791bba37cc30d8eab1c0e3b041bf89551d22187c75386cc9287372c4a149e1815217c24efc37f1b96381c4a1cdd5104637744a1409d9dde3ba44ec40779dee1eca019c09d00ee144427280330491151e1c9838f05c2151a4eece0706fd1ef600f802310fe08646f984b11b963772362cb591eaa3b6426b86c48be30e4c46187bc80ef02742f8851100ee09724edc2e70715276677d86270caa181442c862f10223dbc4ebcf7f13a715c43b249d18456272e1168517137e092a24cc9c7138212624dfc2e7058926f62aa8149072526ee4d786068def214437b49b9899a29aa4dac555118526b6066809b022526ae26683789353125424b825c934f26bc5488bfd0c0d26965ad88510f5d268e7bb8a271ef1239e7728ef708d6239c78549a1812a04624ccc9af164226624cfc9c30dd5267615183049337266c5ac422f845e24424cdcaef0d511df656f877c93332b6440145a9813e0452256c4ad0e710ce619c82c483bb29dc57785af0b5218d446d81dc932f14c4121499584b226463258876931b21bc53b8aef09d90c0e743830286f30de45ac498393822c8457f880492cf259c5ac497d8bf217ea4bdc8630ff525ce43689e292e304545a5496f96a21c0a4b6c1610bc125ae437854e92d31efc08649678d661aa24b2c3af04ba258e78183a91e092586115895c916f245c45b47699d3e3a4c75387688013266c00448019e063c141d7880109a51e165ac818b031a1b243c2495f9bd2247c6f5495d82b617824a7c91b09cd220648b88810de9243e4a7825891cf128476c47578c02122a296c52d0a662d9201dc2c50076092a1dfc8e7077d178e2f187568d8b3b242f186c48bfb243c47385fc85ff3b242f182fe8ef7178c3bd45a78bc6169a3b3c5e30ecd1b3676485e30d991dde48788e70eed18a62f186288bf73b242fd41f191ce243c0f8461f9d92187a24fcec9093d0e1e47383868b33239c48785988a7b239c487853c880b239c20247b791ce243c3db44a591ce243c25242d991ce0b62258c90f096113c648788e709e11836487860c8017243c0058dbd1ba511a62f184688917178c245495b9d923b424acc90f1b75255e4878db892ab3b2476949538a4e14ec2e144af895e17024a7c4b50dbe28424a6cb5b0a5a1554294494b9106286a3e8cb5b0a522ecc29046bd8fa21af222fc15d0bc10de60b4853b08b505161f583c28263117c098845b028a117a0a0cb5916b614b4294814108c50c0e4878ec911ce0c0c2fd860906f11d962f186030ec9252648788e71b8214f42fa81f1128f09e46ea49458a4e24fc1b349439bea37042be4941899a176a49fcad9010e2d5a49ec90f11ce1014258875b094924ee13f8b64927317d41bf4937938216e2498c17b08f924be08380ab04b90fde1fb82f6889f113c2298366924b26dc3034923815201c40e4460990863a7a2f1cfc5161a3f1a2cac90f1b761822160cde30b29081e5ad8b211382172a102c205040e03ea0d8cb53058206c460b85e2923f0a1c141825c92270c3c06583c307cd1c5638a81a5169d24460ae8662921f36bc3c78db092172d6c29c85208f1f1e3c5a8478189ea214228fcb5b0f02147a484c31516a518b6785862c92070b9c125490190223dba47ec4f711f923fe2fb856e91fb139412e8085048d23ee1c88b8d072523e629d824491ef05a4148877291e70f2c5e283c891e30fbc476c0c307950f964738b4b19fe04a41f248eb8f462d5a474c3bf11cf335c0658cd89173372c6ee88b88a4b158c29248e590f23aaa377cb5909821bba471c3d711c3030c1e448db914e22a412c48d3849602741c548d196b229dc2e94781979614523bfc77f0f020962467ca1718262862466c16b02d213b236ec3a912f21b72447c123118d1f661bf8df31c0d177e3ec85de8c5b126c7ad43b9885e1d2c1c7809504b906060ae845a80af0d9c02b836e82a706040a9437f8c5a0dfa17fc62d0c1e378c17f8df70c2e382c30e83b9093e21e43108eab0c0a3b043178ed3111e18a22b7c62d0add232e31683b88c2b18b430a48c98c5a0bfa181c62d06050de631683788dbb1b7412e42dd85ba0b1229ac9c1152229aa297c52f0a6a224a463c03701dd1b163168dcf0c1e378417f86fd0d8923160c1847c807700ec1c548c3872601341c545698abe15a42e541ed9d5a07b2460c22d013601ca3abcee31dfa189c302862f0c7211a43ab848b0c0215c47bf8f6f1022216445fcf0f0caa22f62cf8eee8dfb37dc2ca85a10df922ee5a5804b021907760ee8931125e06b245cc2791be51ffe7bb8f7914661ffa07cceb31d6a03e439848b795b21f8a049c07f012509de13b827116c9190632085f291633acc2778eb4915f138c02583428efb1df427348ad8a4e14e42e5462d9c2a0a6470940c58c5a03144558d8e818b03146d348ab9b32366c6c38bad1b091ffe7bb87ff1ef122965ac86cb10de171e2e38c2109d9228e2938ad906d5227e170839302020d2a352c6a50d560982281c5270a06172a44ec087052208fc5d7823c91372d3401c829103910b5606082d491330284178895507f20e2a44bc66d0cde096244ac04b07de0d0a449c20103fa2d92427c9b708ce) (ReplayFast.packedGroup 6 0x2144485462d8bc63b8c32a8f771ef23bdc42c849714662044400862d0ecd1bb62aa843a8263059409840339ae62d345a78d870e1a00ca09ecd15027a344a366c30f0e6d1b1632b8b648a932d640b484c70a92116a349c94304f237ca31fc51b0a0e08fa300c969169506ee38781ba805b2d4401686008c7b197434d44ff89fe28a2300c4e3169e1c3a1d6c8c90c2e1b321d2cf031e0a0e941d68b648be72d6c2af82fc8bb703ec1c945a585061402264c037039110e630389ab14d5109670588ca86630f9c1e143178cc21e4a0ebc16911f106ee2718b4e82b30fac1e5414b9b46255a097c8550495034e75e895a805b00b45ad89c116a22c842dc409d854a0cba01dc2b30d4900b61f3802d0076162c2bf8334807700b401d8737066900ee01683e7066a2d440168b53134e2d6427588a1169a05a429d870f169e3a1c6b9899f05ea255c6c382bf0e1a01843dc80c50b2a25646e7860f0c2a185c2c98dff1c16232c43c861b05220a540e981590f160efc1e384b11286381c1bf8e9103da255430f8f170b0205446ea89c706f204bc4e08fb308ba290c38a8f571ece3e1c01d803903761ae447a88ef0de602743c580cb0186035409f8b4b084a20cc32486d908f21bb204ec3cb07a603940708d1319da02743c5866d10e2192431e86b7084a08f436c8316813b2d2c67f81190b3202842fb856f0af63af44ad809d1ef212a44f289e905460cc415d403b8b0205443c5853b169a05a4148869b03ae00c40a58b9101862d2c0658b4d0522248c29d81690f1620cc32485eb0d6e10643f580eb045614343ac803b01a61c2a0a5c3cb015a0f4c336864911261adc20c814b04790cc613f87c4862f1f843e541d3969a228438a8a13105e0bac42841598452158c24c413f8c7e17ca056cb4b0d36248c0eb81d3060a1efc248841c81530c5c33f40618f7203144ac8dcf0582372c1df8033878e12c2016cb4d0e2a2d4c5a884eb005a0c3c195833114362d6429d806109d62d341488b5116a600b41878a1b16b205a4186853b06620cac38c8307006616041e084eb061e286c5ac853b0b161c3c5a784d102a214342b185550a16284c58684b5052a1ba44b686e303d228f2019c033099a28a4053849880c310e4590830d060e02a42668a29138e0182054cb590a762d340b4829106f200ac0e384590846214409f80a9137a1d7c11680790be20f4c1ec824902b202b221cc30f14362d6429d830d060e132450d8b590a762d340b48a130872031c4284505861e1cda265c1b30f8113264e389c100c3215c335806088732d3450d8b5902d214ec3878b4f052228a450984cd10a213e40158459045a01e427a8073118217c411f824901422d2c3bc87d7161a21c43e340a784560186116824a806700ac4f081c6805b1cdc2758b5116a600b450d8b590a762d340b4858b146e2dfc01889d11bfe0f9c78b8e8705223d9c6b987b9018a1c3c38c82f512ae00cc2758a1b16b214ec0b4858b0a16290425a8a128067126444f8a291426133442884f9005600cc362402d96a6229c60b8b4d0b162d4451b8b7f006227446ff858107ce3c5c2688e8702a23a7c1488f671dde35cc3dc80c512b216547c3870f14b20afc17a829512ae373c30788c90c2e290444f806102d605a40b1815b088e154c5ac8f5504963ecc26b886f144a18ac4df82e709da200428288c307260d2c577865d01f209740168dc10bb618746e484c90582132c70580a7119621e47558ec112aa187c31086050c5e18e423483df070a122c30085711efe3dbc40888591e1e3bec7738ed90eda021c07d80c3048609c4051406187ce2d445a98a3716fe2d3401888a7057e290444f82950e2e1c3c454858109a20544148806109a22dfc0a8829103a207ec0fe81ff147e227c12e807f11860e8c173838f0496011c115868f0a0a0922030c1c9038e00dc21c84e5149a05e42db82a51696225c1528b4b052a0a4442582650c561924349841910ee14140304439969a2d445a98b7f0062229c15f8a410e1e0bd44ab82951b0e1c5c60b89d11ae610e41df83c688733a1c6ff8d730f7203142ca89591b9e183c46486171baa378437e8e0b119621e474f8eab0c322d3401b83e716fe227c2c08f1716a6162c01884d116a20a447b386c50f7a381c1bf8e910ee23a9c4aa861f087214144df8a47049510e61f38f170b4a10e4500801f05660f9c21c84c90996029c05180c311e21db40ee80e500dd2806500838b12b60c8c7598ebc8b4b2d64428843b08ba1df42d24a4d84ba151c1d1805b14970a7c15d4a4782ea1a3a362cdd51d3e3bbc4ac85951f0e259412e807f11860c8c7598a45048e09243be853f0a763ecc3624a45808e01741c64a41852a160426881510ac6155451f86e303d22c3438f8b4b018628ea51fc50d0a1626fc347824a947b1c7c5a58a3b8f7e22ea51bcb4f0e1d272e11589ca936b19744da8892946b058c0e44a31807217424f0c45b08b2142c4f04a2f83a6176a516c09b071528ae11686e894532ff45354a1b93762ff24d3c8a1134d285e4d48f78848309045cc8242933312c46e54439933210e421d4a138c0e29ac266845a94033e1c5ac8a0113323eca508c4b10af9283e2178546941b3acc75a8481121a2d9a36ecf031e0a0ebc36e4a019ece2d647aa84d7013924de49b8b5a93fb102c4bfc5b30915)))) (q (q (ReplayFast.packedGroup 6 0x258437443bf96b221bc50d89af15de23441878a61144a1c5c33681dc867312d45234331961619b440384b50f3107765a588f107ae0772030c061066a0cc43ae873686632d445a98061005a22044cf82bf052a00b45a9806111420d045a889a716b22d341df84eb14b61c3c5a78b4d0a7605a414883390c9a0cc21e0c0e101c61a6a1dfcb5109d600b45a98061133e220c3bc86b70e310cc614a878b083208fc1158a00864b2d2c3df899d16c901861928b7f00c227045ad89af16b2270c4e38b51005a2d341df806113862d44016877906620afa1dfc29102d214ec15f82950f16193420c823f04561ba401889bf04950ce64e08b5b135e2d640b4853b052219343c58419047e08ac14a8b7f0dd200c44e84131824a049c3df81310a5a124422e433182e2209a192cb51169e1c3a162c78b0c9a20c422a406180c20b1216dc53f11390b165a88bfc85131b7c403422f845a01e411f41e5863a0c942bf413f84960ce42bf40839a2a344c477813280c300b45a88b5314c21e2c275802d16a22d4c4408a610e1e2d345a7829516fe020c6b987b9018a16544ac84eb005a2d445a98881077e222c4ab8dcf0c1e1c64530870f1b0e06145a68b4f0e1a018430a82950066372c26884e916fe1c546768e9f1ece167c7c385811bfe382c46583f10782209c6e082910af23c5c3498e0706fe21f475586190ee2255430f813f045e08a45338ed91dce188c37d83ef054a23c42db8e8707a63a4413b8ea703ae3d543028a5710b23c3c77e8ee3013e256c08f8ebd13ee107209fcd730f7203142ca895909d600b45a88b5311020efc44589571b9e183c38c8a610e1e361c0c28b4d169e1c3403086151bfe382c46583f116fe3d9c67680330e2a13a426883c1104e372c6e085790d26381c1bf887d1d3e3aac30c877112aa187c14a8f17052216042cf8f871baa2c2c09f864d0afa16fc20c81e50512137429f893514e208ac28b86e90b360ce412542899db23b9c311828907de3a1c7488ea711623af44ad8ee31dfa3c3c42c840914ae254c0b489e1047a10e418780310d8a08fc3e387c504560aac41986e3049601140fb82db05890a26530864d1616375478b82911b82061414a870f169e1c3438c8d871102167c7c38b4b19fa20cc3e38a730ade1da44ad8ee31dfa3c3c42c840914ae254c0b489e1047a10e4144827f061e2d941e98a6881070cc4530870f169a2d3c14a87151102020c117873681072d3453080c31696264414885510112192c14a87150e1e2d3c4408b0b10661c7c3e386e3132e254c0b489e1047a020c21c896105061c2c1878a550d4d0cc61988a5b8e1e2d3c50d8a64932f2d642828a1a8df708a413c82911b8206142cf8b4b19fa154404486fa85b70b6c32e46c5851209fc3df86c4904f193441343c19ae61ee4062859512b2373c307870f1b0e06145a68b4f0e1a018430a8dff1c16232c1f885811b963a7c2cf8f8701862d2c67e8f170aa226440448dc1052215e43498e0706fe21f475586190ee2255430f83c1011214fc49a8a5b14e10f0676c8ee70c460f0413c82290df50f065a680c3169626441488dc10112192c78b8cfd078237fc2c08185052a1c342cf8d731baa2c2c419857d0e3e1f1c3718a730ade1da44ad8ee31dfa3c3c42c840914ae254c0b489e1047a020c4b082830e16295435346fb932e14f42fb856f0ed2256c7718efd1e1e21642048a5712a61bea4cbc2291a2a344c09e869704ee265a539c5f70f6e37a42b5813d127529c61488727047e29b60b584ec94b70f0406489d091032d6c590888114b6144a117c30f045e286c5ac4a6987c20f2a533c3d70a7e021c1e5824307c209da532c43913c22d62531c3d70789211e06188471379298638b8719148d201e327880694bf2d6c11484f694bb14ec2904a5b8f2e0afa52bcb591eaa135c408862f1ede233a52ac2db0589294e20e83048d6f2c2c487864d0d6d293e0d0819f049529363db856e942f058c12449d3942e3dda467c4d7116e3dfc7d989d282db2d3c58588310dc205b43b145979be624e220fc41f0cfe165c13048b788ce22da0f8c1f106fd13b65ac8a7710de13b20f2cb0b0db2233c0f287c48f331b7c5234303860617ec43f879889ef14ec4288520817b13dc29f80bc948f236c4bd82588fa321443e84a4390a20de2520c4b10af105b6326816c891720447ad8f6f1ed63dfc7bd8571091521b64d78b588b2f21ec436859690832c2c32788410dc21d8a2ecc1c716f2176217ac2f512ad1ae601c86b8947f222c4ab4a3d9d7e256a27fca770e2e1c6446d84fe946f107408c414d8b4237ca0a3c14d028e2d92172c2e5038916ce4db860680773454689803b0265122e236840b08d216cc1ef848b0709284e1fc8a2c88c705ac2ea445d96b2118c5cd845c94031ba439b4533898e14cc1ec829b0579278621188510dd200c2488c19f122104c65ac8125024e04c420e422f861a08bc374496795de259a4ebc7690b263af24dec5eb17f926ae590880292d31a1434f826086630c3c1984923961a2c0428f490b81420e3a47cc2b301f1027604e8b4a91df001435248ed8d3607240b584ec845f214411745a98b522d2a470c19f045d21de1f588ec90e30a940894115813e0a9408a4857892a118a3f5cf6f0ece18dc7ad8f5709ae275a3e5c3eb11c11ef61fa8f6e8de7) (q (ReplayFast.packedGroup 6 0x1c2a0a2c8ff01a60d5c2a841419ef2274c4f289e9092a01fc37d87c4826314c4376406190ce2d6c60e820716a100b65a88823005a01840988b531232245418788a911b6212c09f8b4b07de15fa09fcb0b051104c625684e280c304c42758883099a2d44514882309c626bc5ac802d00c22714207826d110227044e3853b0cd6148411686e9027d00b6016830f0e6d00b64408883005a04c426684eb16a2230451489c7135e2d643d7866b045a2802098c88309d62d440988b530a0a286a098c8810c960bac06183e316b22d341a08b511172208c0d08779028a0fac0ef883316fe134427481e5061a0cac0988bcb10a2026c4678555072a0eac1d381490cba11640b2825d083a16b2098c14102622d94449828f05460aec465811e83bf0bac1f588810c961f2c061814507c62d645a6834116a222e44118b7f09a213a41868325129a214430a841701c603840ef8a2e919f1efc5b282a3023d232e3eb88c981421a02460c91d12360afa175c823110206845a88779169a22045a5883316b2208c14883790a7605a421184210d4e2dfc4f0822d00f2248c03988c1049106865ac8b4d05220de429d8169045e21440d082ea918302843eb87c69173247448d82be9117193c3e34885909a0972441c82309b522065a88b5b10ce30741034867904612b4271420796b61e34580820687cb33b41f2485b8036006400e870a90ab3b0425d45b3914216ca256c4ad00c1213e5ad84150abe10ea422c56f0b32168447f483190de0de22e8c85b0ba1209e18389be87c70f4c1f183c890472d3c5a8870e8f6f0fac35f473d860e1cf23a9c2910ea50f7e1f580c311e50e161ef83848f53025408d46298c5e3b8c3148efd1039192e32584ac83a32d340e8868e8f3319242d847939e16101a0e8c15b03a2071a3c4c87d1d551da601b81c289fb23e44584231846213f210fc21f0b611d3e19f824a838328c40e046fb923e08f230acb4b017e185237ac8670ff50ffe57f894a877b0ef41ff46f390462772352cd150d4a344a35bc6e312c11ad6293822e8d2f0b641e346939d8211e2325c06109c62d445a7870e8c3f345434b8d128c2f3a1c2c945ff8c7617fa1c7c0fb071d185604d811a826304c45ac45f7892227622bccdc11b9215e434945f59dfa3c3a2d7c3d3082116b601b806a8b371d3c06945938af6034c51e85931d3e17e22cac4150a761e4a2b7cdc10a7a23fc4a38a4c8aa337a46f5856b127515261f383c285ab004c00a82d48a6705cc0c3888487e318541f8452d91920fc2292c6150c2d11a6464861687bf11a41ef43bd88d20ef225dc9550c3d12464aa8ee888f32554773437786ee2562062c0c512b1118e70688ca88ab36944ab44399642213a20cc6f316b5105e4d68b4a877f14945ad437f82e62112008c01110a90dce20981a3098212ea1b8c42311c10d062c08532836326f45a841a9835206c219fc0bf11810cc620b85ac865f246c37a4303809e0dca162c04f06e10776473872083a7017449741b79172250a0d9c8110ef5054e0a984630f5101865a880610e3105b601b812303fe00fc0354061805a2d445a9833f16a201840b6866d1696032c3878b4f054a2dfc197416f87ae16ba0b6c4eb005a2d445a9806101962204585816d02de06dc441899f1096243c14a81b3058a2d3c0e9875d077d074e4d38b59169a14ec0b4829109d6074c4e3854908ba0cc20dbcb5117fa2d4c5a8802d067e13ac0168b5116a60184440816f16963a1c6b987b9018a16544ac816d1b8237343078dd51bc233fc16c888b12ae1bf430a86171d3e04a45858f67169a0a540c281b703660b146768b4f1b0e00cc3868b7f128638344a488cb06fe21e47488eab03da18644aa861f06821c340b78b4b1d0e0fbc74f812919fe375478b80cb0b3e3e1c50d84d7061e37fc3db856f0ed217e44ad83031dd23b943118efd1e1e2164204862f119e3dbc2cd81dd07e90d065ac853b13c211742a48330867f12d45304331969a2dfc4f0853b02d213442748b4b07de0a4406587150ffa02b43e387c10dc6258437488f101ca1b1411e41dd9db2126c31d8f0a82df19b41988789067105b60168b0b09d62d445a9806101961de419881dd1106267c487816d0eba0efa0b6cdd51ae61ee406285950b4218444ac8cff05b2222c4ab8dcf1bc237dc30a802d16a20b1401989431c1a232c1f88b530b26361c5a58129169a01844cf816d0e1a33b42cc85f506fe21f430d80cb1ece0cd419f834109d213447438e9103da255430f814511022d2c7438e91133e05b44d38b591eae260c7d985a11e2e032c7c385811bfe23c42fb83d707a615bc76c83250af6275c773816f12b612a42f141dd96a207745fe43bf96960cd40a241dd89d600b45a88b5300c222043bc833116963a1c6ea8d730f7203142ca85a10c22256467f82d91116255c6e78de11bee185430b83ef1d3e04a44c18fb316163c5c2cf8b4d1bfe0efc20c8779143626bc1878a610e2e1ff433681b308f2077220cce0b1eae232c43c8eab0c321c5c19c818503660b140b68ced023a361c019870d16fe16644a185f50bee0dfc2b787710ed225544ad861f1dd2188c30287791f0e1c543fe86b511621c342d08dd51e2e032c14a81b313c233b43b185990dc617dc2b785f90bf63b9477e8f0f10b220443b38f5b09363c2c31d8ed90eda) (ReplayFast.packedGroup 6 0x1b0614884e500a6058c26745f18be22d6a10ec5630f99085610a821d14290be6360890505f108362bb8b4f1b0e363c10647ed9b92378c37e47af969a13040b4865d034617623d0c4c10cf11d964c48b528ea7133453f81c68a8b0f9c278c2ef11850a164f38b5883e31514142414d91d215dc6c7814b1b9613c40a681f08e7f3dfc375c5710dd51cc64fa8f668e472d340ff803711d91bd65a58121134102665a5809910e117662ec8b4c8ddf01e435646ed859e1972209cb590826120c37746eb8c061d943ab810507790ade1ac82b684331c0c0d28b4c842301f42ee42099b32366c10c8b4d0b6a2d3c10882088d17028434581128b931e342e445799696012c3a483f9060914f63a98b4c88ff07fc02184b888eb2d4c45084cd098214d222cc47508b104b65a5848308fe00fc151812d060912c66768b4b19fe04a42b741f191d215dc6c7814b078e12c42bc8dc10a7a07c44a389388b470c2c2d1457d8afa2d62360c6d7120e0be22f8c5610875168e2d185f116b627042dc46b1828a014a356c1690fdd1a462a8834f0ad50eae2c483aa86bb0d743984339881e0ce2328c2830479192e1a380b90685187e171847c88670aac219461580fe19422fbc49f0c4117c62c487368b9f0aa417b45c582f209721aac4e506aa09da2b5cde91bd615ac4af827f06aa1fb22d8c2a7051116be4d986f48b5b34543568d128b531ac45a945a3820a1ce22becaef0af9164e42588068afb2d6454388a481d303a42be425f96b61e0c56f806080a71394029825c84ab095412f82448777168c5f383ba8afb039411e453196b61e34430413789ca04dc13b420984120972256ca8f0aad126635383ca80e301c411e4285850a08f2245c0e300dd116615c8b6685af103c4ca42d385ae0b4a219c6e30e7e0bb2142c2850502097220bc22b0d210836106875b029505465a5804b054a0542208c12708210fde3e18c030f8901ce116807287570c2c3604395914e225a029c07f00a50df62ae8b6485d704dc03541b39dca3d540ee8ef709363c4442c83cf03650ad61148563087502a650f8a2101510a262ae83f684db013c02585b084271584462420d8ae6052c391845483db20cc1be41e9884e1fea0f2cb4b00ce294a0dbcb5902ce133c0558460835706ac115817f12d9039e05b80e7068905161398144834302bc125415196960fe42d441499dde077432a849b080e122a0a2c167099d04162c58b2116b502464e486ea80c3171461485c2805b2d44433802d16b6307410340319be6118a016c82309c63d9c268802d0b123e1c6ff858110ce162c0308f171ae61ee4062800b012237046e6860f1baa37840a88b51169a1c3438787170e32361c3d1840f1b1e3ecc777814b0dfa10941f881491baa35cc3dc80c5012237046e68de1169a208c38684eb16a200b43878d871b1e052c37e8dff084a219c38b87190f46018410682bf036a212c27184d116fe0c3c0a881051d3e3a1c43c8eab11d200cc0db89dd0ee205140188b530a760a545248a59034a0f9c2c0858b061e272c4288523104e2c342aa824b12c21b8c38f87c114322d2c41488350fe6287c4ea8a210aae173c24480c3056a0c920a2c02d1bfe37546b987b9018a02446e08dcd1bc22d34411870d09d62d442c4870f1b0e363c0a586fd084a3a1c43c800b0c1e0fc403088670e2e1c6420781051d3e3aac30c84bb1eae2d4c77787a31f66138c7b384d116fe3e1c2c0858b1e2e05447488ea70342079421988e91eee00cc2fb857d028907965a6853b0e2e1c643d1820d057e0a54187882708ba00c45a681690a7629640d2830f1396092c2918961161a1b8c0ba8a19092a0a4402a870a834302440d0882282932d647aa84d716a63a1c45088791d3e3aac30c814911d200ca0a4ce9f0afa06dc4ee8e910ee23a9c25d85f7028b05142c94141923e075a082c8a116a502465a98823005a0244433806116a20c3c106815111422dfc26882bf123206d40de8581169a0f9c3bc81a503be0a4415588330fe625c45a58847012a23c445d87bf01c2155444f841d0cba28d2056ca4316b102465a8886716b63074103406196a6018401684eb169a2d44433882309b6162c38b80910b023c5c0a88a1b16b214ec38781a50e32103c7778149099a28a44e38213096a117442581b51bfe37546b987b9018a37046e68de1169a1c346c38d8f02961bf42128e8710f213ac26d8a290016183c1f88dc91bba0f9c2718a1b16b205a429d8f5711823ecc7b38f8709a20a4442d814103ca02b46f989dd1d2207b47568619097617dc2c9810511fd07966b987b9018a37346f08d871b1e052c37e84251d0e21e4005860f07e233f416c8033036e15f44ee8e9103da3ab430c84bb0bee164c47f856b0c3e33b452641498122208c03084eb16a2136c50d81a0820b15f44748032815b37a42b5895f0aa2074c3df81050b5d02465a984eb16a21de401680611046136c4338151169a286c5ac853b034a1c642c08091099a28a44e384b5104e117414a81b5037a077c41980ac81232d34411802d00c213ac5a884db14362d640b4853b0e2e219c38c840f034a2dfc1bc84590a16145c211842107ce2d3414886a713c219e442d8091029217c20efc1b10f421a02056cb4d0522271c1f384d11696030c0568035049608ac4b0849903d2155451d414985c2))) (q (ReplayFast.packedGroup 6 0x2e644a80b9068d0ba61f782e8838b0e440e280a1161a1f022dacb4f1b0a16d43cc494f8fda1092259ca7710ca12ca1edc3db0789235e293853f040d22be45788d6862305ac18848d78ac6283a144c4e90511186e4578b4e885b2b644a742d391ae14d2052c2d30149105e21684168b4b07ec0b185a48c33186430d86091d550ee62af83b893bf0fbc0618448806723a451f89df00662d4438749db93b6092a460c3f9013e0b9c46043c791d20f1a224c6e90785110e22184490bb129c60908095023d29b65ac886b1446174a534c0b701fa0e4a3cccd8f029509665a588970f3209622e9c5d316b1277e1148dff13bd299e5ab80fb06d1299605086490c9a2d2c1fc838a85e704141794a618dd223e24a9c021004600745ac853912a516c62c285b082933bbc76d8ee31dfa23841e78721080e204431881488b8f171c5ac48c781f610bc1478135118d29765ad8b210b9106c65a888330361296e6f08df694b329dc5a9480d901a2d624a2cad91289215e185885694af05d40fb4343809e0c3c17783e709c623641a14a55961a25a22e5c78d0b951a86293893f06cd08e611c86a1015129365ac8ad9050920360b5880d184a175a524cb59135e19fc130886b11a109ae58686e304d61c7a523cb0d0ac6172a457c17903f62762174c2e9115d290e5908b5a83c720cc32781e281d704e407542c782fa1a3a123c2c714a9090e12182470a4e29b242bc30f10ad20f627482f68c3b3a7c07c861c8ba7174c5f585d687030e045a54009960a20f454780088f371e6c5ad4a3b96ce2b94343488989d6222251cc10112b128d61f38a0e8a072c342814a2f81fe1c1250fcf6711cd171610285c492772d3c0ff893a94331e344034a158596209a4d4c2c914a90b7616482dc90af286c5a9472589d62a44392445196b214e44d4885708a2059412e485796b20b3c42b490596ae020448249f796a21c0a4fac8e900651cfe7b786310e7d0aee1cc82bb085d27a62418a2711a105860b08017014e14ec02a41d58f9207543e049e796a21c0a4f2c9c312f527665a781f516fe07da4ebcb510e0525de5ad85850a5123ae044808711d616fa3cdc9b713ad0ae657787d512ee28e415c476396ae0f5c3cd46e1961a1b843b1480b887a202a3a5c55f0e95275e56d85c293ab0f5c2c349d1807e04322a4c30b0a91272e3dd824a9393149c28385ca938f0fe417788ae938b27c47b349bd8e2a13ac5fd847e93672d6c29c84150be10ffe54883fe935b1a2c3e249a18936267e2508f0a8acf2d6c4db856692a72d6420a883196b209742418952888f1b8c0c187c081b3035406c836684fb05ac223412b84fa04aa3d0c2d11061161e20e87a104b90fa62c383e905ed1c9e14887268eef1ddc381870f169e2d3438a84c10f5e2d5c2a6899e86fb15541be499f87ae1d324cec5630a8d1dde3bb8b568f5f2d340b281fb0bb11dde381870f169e0f5c389801d0f5d17f63bb85fd1699262e52e8b5a8eeb063c0c681290d4a2d2a2eec5dd0dbe20cc2c6437786ee366406287b91ae635c45d58d9a84072d3c5a682030ee9163e5a88b5b1642163a397cb5707ae262a338c0cb0ce10cce01c83328b8b17145a744a584521cba0a6c4a5029913de27b8b5a83d306140f448478196211a042c08516ad11fe23f8b4e842308b410842b5856a2d6a098c13116b507b60f68b4a835710b40d5447188e22d6a4c1c70f16a125ee48a897a922f245c4c145c396b6172c60f85c280eb02fc03a408d811a2d32345c2ab0d150eee1dd8b4a80930c340244091923602422cac59516b51cf6215873c932324644c848bb9176083225bc173030e2d6c57f84b6932f2d3c196832b05c219740f9453393822d644dd8ad90e320a144f589ed0a6610e234eca890d39070e5a68b570a9a070c34c80850cb903b601c80ec932b149c56d893f0fe1262621788fa8e6b118439a81c692e326dc2a0496d869a009c1a146178c2e2d4a2e4c5c916b5256e5718ae916cd014e0298b5692b30d2c5bf834c80c301845ad40538a7e08a45ab808706ce0dac03780fd00a5106e18588f88713106c1c4495796ae021c32d836712ab2d644db88ca92a70b3c22e494b85a20d9a139c27303f614021f6c58707da0f324a4c78315b6172a39ac02b0e69251e5a882be9277010c21442bd8b060af202dcb5707ae01ec49c80f306d6016c3ce46458242191249ccb5707ae01ec1b342bb923e058c11e412b854604ac15d492f845209dc12245c5897207d402185c4837f2d3414881690a7a2e940df490f8866241e5d281ee810b0214482c39d06d523e61eb88f08a6314c45ad479594ee2d4a106c20d147d14c62988c250f2908c603d823091e704145a848ef8dae1de434048e79dfa189c302862f0c720e143ab85711efe3dbc408885911c3128478748cb8a4e14fc2e548c18ac60e2a2a0ca770a8122ee0a585b5147d1c463888b50914b1c0c5a6489f93622d620a6c14d13b91fe63c187f8910f2d3c12e865d00d21fda441c34f04ed1da63b4825c91030a444434871969e197412e817b0fed219e0fd865d083a1e8604080f2811b068c3d04075811a01d20c0c18116b11ea65a581210f51218603d80f285ab026c16a483585560a72414cb51102620a42f54823851e0aea3fdc1f30dc612e43f7c8330ec51f365a781a309b611fa3d6c7ad04b9) (q (ReplayFast.packedGroup 6 0x29b44b443699432242c3e0418788be061c2f042f796b229dc34442c78f46201214bc2910f4e1eac12481690cb22d62110c175085d084604387f083b70a5c09f86df0dfe276a0c2c0cb004a2d2c5a9818116420254336866f084e2c0439b8a63078a244c1868b5707b20f4c3818b4d030a00945a581810cda19bc0658b5312261c0c5a68a6316ae1cdc18683071642109c58081db004a2d2c33780cb14c62d5c3c68be716021e8c36f858d00e5076e40188050a4e01e405386ad0a6506165008297033e1e8c1158803100a14cc29387f110a2057414886f701ca14ac0e4855d112502760128b4b16a6060404a866f013a1c0c5a6818507ae2d5c1088025169602543368703169a01240ed84f50496000415f42118e6e0844590829706e21e8c299421189ea1ba20c2c0cb012a1c0c5a683e7078a0f2c28d85190309076e28c851b004a2d2c5a98703169a025414b819f06e2198c44b818796b205ac432899514ee171a0c2c2c709ea1ba20c0c5890e7102760128b4b0cda2d4c46d8716812b2d3c3874025830e1524012809510c206045ab81851eae2d6467688e90aee031400580cb16421c3c1068dcf0c1e361c7438f171db2012c09483f91f0e1e345808297112e33fc04e86f5127a250c6e582c10a4a118c53c849f0e062d346b98211033e0d04386809d1baa33fc2118e9f0a3616146ff845f108a2774371817f02ea27cc2fc87711ece03e477184790bf63bf431d86271e2211ac3028859093620447ad8f6f1ed618dc395857108da0e144bf840b1ef63ddc7bc848f0ffe124c0ed81d484230f8c10882a90aba20f2108cb59169a05740cf834108460844115852a830f0cfc04a886103022d5c0c28b59019627041fc8b0114021ba428d85190a0e05640c38702843b0aa42ae858505ed08465a68893064a07a626285d883b70aac30041879642032c5a680490496209c16488b90e2e1c5440288970d5a1bd4148816901ca197a0c2c9c115b226ac48e82be8303218404a89c10f1a2c040658a630a36146438182d5169a298414b8897013a060415f8995037a26aa0c0cb4d033e2d6422f86e30ffa132c15f410b969a2d640ae819f03021bb42ec409587f22c843c680cb03b610b45ab83010e062d3443080950402087204acb210f1a076c2168b570e062d3438a8861030e29443fe8a9309d600940258173030a0fe44e08b01019608441b482d101ce07a408585ed155e088404a851b0a32143c1eb8b530d061eec43383d10f810c062c083d5079108764308b010ffa1e34025818715261c0c5a6871509d612e43fb86e30f8207540ed8a510d0605cc0c2867116a619cc432830103d2179a108cb210f1a076c2168b570196141c51e41db8e062d3438a8861030e2a4c275804b16022d6410881db098e131410e836916b21c0c5a681db16a613142638b0110c2061c52887fd004a27043c680cb065e25ec085436996ae0da44cf8665085114f6371845e843b05cc430818714a20b440f484eb004a012c1fc80e716b21c0c5a681db16a6131426387150ffa2a4c3c68b010196042c1978b57012a1a0c53183d70a3619ec3fd8726812b012c1fc809d043a028404a87c10cba0f4637187f6843b044c15182a9071e143c1be83d10791042e275804b07f20bc45048345043a07143e0810b01421a0c44c811305460df20edc8610e062d3438a81da84232c844e0878d0a4e22b44d5891b16ad061e0c281870422236c5a94211830a152459089c1112228a45a684cd0e2a2d4c27f81db96b22d34012804b00020fe459089c11602076c48d88051006149c19f853d052205a401a80a710a202b412580550e6a074407341db96ae14e401f80cb010e084201fca7d16ad00960128b57007e02445a9403f8e1e2d3c1f58b53004a2d5c2a48a91164227040658703134e228441788b9169a2d6438b82bf0a6a200c38a8897052a149c29e82910f5e1bd401a870b10a228bc05640258a922a4459089c101962a0429a870f112213345a78b4d0e2a2d4c4d38b590a7200fc012851911a500fe15f81bd0f5e0f5c51e81590a361c9c3be86990e9a107433d803f006e01ac19041cd839a076c3e3402587d6032c3b68025147908465a687af083a0f5c07941c38f5e1072012cb010a9227040658b2115021c3c5a78a9111222d3438a8b53030a146c3b089a70a6a13345a7821101222d641db8001049600940e1476182b61784371817f0ec1084604d8210950322845a94a7f82ea097253ec399101d28f61f58790933f0a8c1548a668a931624065854892d71d943e549118c7611aa469c3d70f9521865a7870e813b2d2c025809c8f7701240c387bb1222198c5ac816b0cb11eee00083e70f76234c5ab82f1065d196653b86588f770f9c3b687bb0dd108e611c8488909f2bbc4b546bf87ce1afa0f4c187087a07a2342cedb16ae18ec4cf454b8d4e218208bc77910661a12013c027005e045a26fc0d3147a18242fc44018802137c17b431989c60c621d9c51b061e1cda1d8cb5b0a76213a15ec3b30762224a149c54b05260f5415e4a7b885e09741708392920f0c3c1e547719d3e1dc2176c90705d929e630c8e8710f11dc643e87708a830c3c2a08b528ee33aac3b8473f90221cfa15ac53b056929d61a8888286330f9c18c486990d22d4a539c123147f00dc07b488b9606222a507c1690bb1) (ReplayFast.packedGroup 6 0xa861a7873916ae269c0248a63018e030c5a58173135e29dc027873707ce28042b185b1077e215c0cf817d0a2a13ac3a2868703e60a84297865d132e0d121a7c78316421f7c38b4345869e0d120b9c9af14ee219c3bc8717083205cc0b88882802f1de432387d3002d220e3bc8b210e2e1f7a433c1170ef220cc43341a78c9619720ccc1a7033121f641a888e822b04545a54741809e1b8c3a081f290f30a8c1c7486796b21a1c5368a550a29071617081c490c3158c1d384b880ef3b8c2048076909f137c771423184622982367cd8f0d9d1e6e585869e82e72c8415f81730fbd0e26590879a831b062c0c686868227168401840cf861616241c440999696033c04c824a820f041c22e40cd96960fbc37480cd02251f460698490822700f408946d38ba6149c4a54205813208121a3cb5b0a721f42013cb4b09d607bc325834702f2009a03bc0770d95173e7488f6f0dfe1b4a1f9c55b07e6173a41ec7890edd20ae74886fe903b266452047df95b61f7a1a9ca77143613ac49d806704ba0b841a983448ed7264419c473f93a61daa253ce9f1d2627cc3048ea709223bec31388bf0e7d11de23b84a70abe0e841c9442188422852402c4a703fe0ee23f8c6e90e6d15ce2b98b5a8efb2c8416f877c8dff190437f47eb9bfe09e212fcb5b0f46097a3ddc1fb14ad1dae317876a8bbb37fc3ec447b96b626c42ee447788ee11ec17647a59f6600947d84317862e2d6a05bc0b701fa0e4215ac2b516b50d6e16f8ace808b0d6c4be4027808a009a3b7c76f08f11dc63178efb0ed72074375427984f21f6239fc60510b21cfa3b0c59f1dde3bda396c0870e591d3e46d88688cd707fc021806a87872d6c1e1866b1456262a0e5c29102d213040d181ca86e72d2c1f58a3686270c4c1b9465b8cb62d5a388c6d914662872298ce930af505264be8148833306642e640ab92221a12038c0ab00e106be0d78711169d08463e3882b04221f12278c55f09e110f65ad843d0a611cd64588b528c13215430484ba8e57141c2bf45b588aa16d46b946659b0a199237fc69308f218263048ea686930d245e083448dfb0a445a6870316a110ce07d88fa85d313d412540178f8e10cc1fb4015802e005437482e88def2d2c09189d08ae72c8449b44558ae6052c22a88ab078d0bae32e82eb04b91bbe27584b885db0bb45a745158a4e2b6c28a46ed84c219fc4b9439987322d3a370c70316a11b7e13c86708cb70f5c32d435386a61792367c14b0eb60b62365c3f50fd61dea2e2c3e7003a0b844c44399873a0e642e246af8a9a22721d3c1ff03f628d2172c65d05ca0e8632e83a1074e224a356c55f05de284a350c55f0f490d662af83f905de0e2a1aac35506b21392344c42514f10d5644183548d070f1c508467382fe11ec516824a8ce3375450845df944a1dac2ef466f87a60c9216cc2d90296115445586968ccb123c6c784550b6a35cc34b44938c1a124a265c5f90bf6183c21684ca829305245ab465f915e2d3a23ccec308f11246761849089773b0c25d46599d82124230cc87d0c31190643e8eac8c0321e430c44639bea118a2fecdf513b90dde1bb8dcc80170ddc00540c5818a37322fdc0c51b9d17e6062800a8bdb17f46e5457391d215ca2bbc8e90aed0b6616c857287ab2a1c1ea41c591f60712121c5ab0485152e0b888ea87fb00542a541ef952607ba10ec3fd0439179e4278b568a830c2c2a045b189d216c22f0ca93111117764a48b5a8b8f2b6435045af8ac61b82252c4150949163648c8640895f12bc5a544b389662d4a1eec6490f160f72004cb1f0011058600781608a93229c4f2448b922a16ba211c29509690ede6ff88e90aee03145a58cff070e04a445d84230a5a109424583b70bfa194c6b943d58d9619fc4378aef13c50ede6c38b4f169633fc094893c841b37fc6c383771baa0edc474852d041a0f52295cd8706ee0bd42118dff0a5a10944fa848a822b0fac08a44938c1e124a265c4250a59124e4a7852c87ab0f54212448f85b215da245cdcf1b960b02216cdd50b42296a213c8c10e9d108e0058dcf0c1d0f566e78de10df90e1e5a58cff02520e1a07bc41d01ed0f461bb8dc10016373430743b79baa002c308860f0b4237046e6436f9362291a1b4c0ff0e69009e013825c865f0b8451c854683ef067c0be81f685bf2d4448d891d057d0b1e54889ba857b17ec42285f8852f34543578d1281e32424078409996960fbc04c40b996ae197416780b9057a0edc1b741ef85be13ac5a781ef174a2222108cb4f05561b8c487420586e21ba20edc2290289061e043853f030b08ac3f8409d883a037c24540999696012c04c400d802a003405386ee812b0c3c47c405f91020a440b1825d083a28fa012cb01019600945a5866f0cda2f9c213818116422d4c04e878d030a146c283805f0e062d3404a878d00f2177204ac897012a0b1c5ab85ef00f602843e387d7052d0256283851b00f201cc148863f0d5a16345ac886509fe29dc4f7880c80bf00945a58b530cda017c46d871680bf00945a581850b021614283850f0a32146c04e878d01962d4c1f380950cda19bc2138be716021c0c5a6804903b6225c000824b00be1e34000897b065e092c178819f12ba1b3c1c5405f833e2d5c10881870dc60da41028b4d033e017c0ba85d9085e231c2668003098a))))) (q (q (q (ReplayFast.packedGroup 6 0x2d340d283c907ce3a7c3be8b5707ae128476d8ced0aee17e46b984550bf6183c7438b4d0e1a2c844e08b530e1e361c1e3899905821494087804f0f063e1c777811306560c647b3828f16b23d5456d84d7040e29dc3c28a6d0d4a3c5c4788cfd1bfe10940a686011d2220ac24f8ea71df61884787860510b218bc40883b51ede1cac28d8f7f120a15c4236838512fe102c7bd8f6b1eb6126c39080d3070603e432f82510522021c50b411387923a7c3be8b5707ae128476d8ced0aee17e46b984550bf6183c7438b4d0e1a2c844e08b530e1e361c1e3899905821494087804f0f063e1c7778dd5022e20cc6ee873302261cd430088e5093e1a4c310811506323d9c0a4804f0792045418c8f670efa2d5c2508eef021e045c3c188330e661cd476d8e9f1d0e35cc22a8b2113821c3c6c383c7169a1c342bb85fb13320b046ea8ddd022623943498efb1e1e17e430785250c02127c3108b0107ae1c4c456803f069e0ee438587af099a00e408b8b5707ae1c4c3ff89c116422c043c188ad10661ccc1f38f870e2e085422780d5079508567ab83cf0c5e0c8c5ab83d7007e19ec580804907ce2c844e08b530e1e10840cc8a6b09d61c940f984ef02ea08542e643239f620e24375414996b23d5426b8a7714da37fc35286f31e2e23c47488cfd1d4e21140698148851f2d5c1eb8b4d0e260a3c14c871701ba0ecc0bc81fb06b20e542dd428f96ae0f5c38983e7169a216c1d980230f5e16dc1dc84c5098e0a7c15380fb0eda03543c340dd96f20a6c14783e716ae11fc27484d101f61e1c47d80dd064619aa195cb57169a27043c18b2107aa0c3c1f38b5707ae2d3438983590b8a0ecc385847f051e0a6c27484d1065610ca1eacb5915b60dbc42b83a70ddd0d665a6817903f61ebc1ac81f28767171412e421584960b4449c41998a0a236c1d985190e3e14f424c41158f06043c41987331602045c1f3877d16ae0f5c59089c116a61c3c5a6804f061e0f543be8b2113821c3c580810f10661e0c1a78b5707ae2d34456803f0cf61c4c1878b53009e1c2c08a83b90f5e00e42668a6b09d607cc3a081750dd224e416881990b9a08544b443d596b22b6c1038a7710ae0c0c3fc8a49139213ac2878003033224144328a7b057e07ec0da87fa87932d4c59089c10efa2a4441789a716b22d340d287af079200dc0df43c996ae021c3b1424d849a276a1dfc99d07460e821dccb4d0cf61a6a1dacf871f621bac1c4cf1710350d3e1488b4c822b2d3442d8713007e1d3432e81650dce1d4c26a410f8e06013c086cb21022a1df45ab84a11dde3b6c67f848f1ae60b642fd8b4d0e1a0f944cc82c10b4237546ee80310bf2183c1f88b4b025233b406183eb07ae241c3878d870b32165c30c849f0c422c043d487831f0e06941e48f1701de2d647aa847b09ae18140128585060237fc16288450c2e1bfc3908efb093623847ad8859102218c47b88f7f0ae211b41c2897f08163dec7b58f670e960ed441a847681df2c8408a8b0113821e0c4e4877d16ae2d2c06183eb0eda3c5c2508eef1db633fc2478d7305b217ec5a6870d07ca266416085a11baa377401885f90c1e0fc40948ced0e1e361c2cc85970c32127c31083d70f523e1c01f8e871d2220ac77d8f0f10b210240868b210efa2d5c2508eef1db633fc2478d7305b217ec5a6870d07ca266416085a11bba00c42fc860f07e22d2c0948ced1b0e16642cb8619093e1884743882b1df63c3c42c84091d222c043c18f871bfe211430b872109360fd40778783164211ec0dd8025021d03be7ab8f5b0ece3ec43d280ee821b3d9c0868b5702522d343868d731dde0aac6ff88450c2e1c8424d86cb1f621e9428c851b053a0b54385834f0dd10436086838903c90ed65a6888f10e206ea1c4c1c309d6133423241918046008407c41898312062c39a418f831e064439a43838032006c07c435989d626e206bc0d70d35081e0038b5b15b6081a199cb5b0f060e22087c6e7021d0c0e5ad8b0108f50b167438e90842f3a1c30b857b0921001e003821685732d5c449852f0cba02041da836a800f01240038737060e029a158c49f1056188c3028628821f2d2c0f2887d0b0d03be27186e70e960d641fc841d0772201401b82ab021e0a740774007800e2d4a10bcb4d0e05080e4cc85ed080a35cc3298d86832f0b4453341938d4e272a047c6a7011d05ce46c88df14d5001e39c89a714ee05cc43787370a0a215c18681990e8a064c0cb873902e6269c39b8505000e215c5448a8f0e8a29dc437819907ce0c0c30583830406279c5a6833306e221a418a875e840726bc53b81170ef220cc49183d512d20ccc15c821707b6155c409834483272d2c162896b0efa182c2e8838303260ccc2be833f1349001e4d3885715122a3c3a28a7710de066457789af0afa266c142818d1442065c53b886f03320c0c305838305620ccc1018869130e155c35188130fd220b400342a18832031c5314173854205ca1a7c17508bd0a865ab8a7707ae1b340cc82d10e5905ce1a78b57135e29dc0278a6300920f5c06180c716960efc5ab8a6301862d2c063804902e60a8420c83710f062b6c590824b0fc6000449082be85430a840cb43bf8e6e280442b819f09d61d1443088670ef2211c29c88510d321c4c22f8299102e05d4385434f969a25ba1a2c779108d) (q (ReplayFast.packedGroup 6 0x17ec216842510563bec78784cb14f2127c3108f55079e2d2c01781291baa2d343868fb31f0e1c3c6c3884513e61c8420388110ef63c5c24d421988a61eba10ac19f0f75063e6b987b919fe0b646ff84cb0bf610b4212819914f23a7c5a58dd5169a1c340178fb31f0e3bbc67683e5025226643798789031e2d647aa89af09ae2bbc5a9870f050a361c4228f17094e079e7b389c510ae271a0c7c1991ae633fc16c8dff169a1c341f289990de633b43bc802f1f0e3c5c3878b4b00960fe406187a9169a2d6c1a080491ae61ee467f82d9099617ec216842514f23a7c3c48e871d2218245a981291baa1c347d98eef1b0e027c4228f6713e6085c77d86250caa216420486cb093607744be8383031e062427e86bd0dba14ec19f8f0b042a079c77b409f87f2138c2af86ad0e8e005410e86730742027a10acb5b014e214412585230d1e2c3437189ad03a9043e7438b5311422d347778ed910563bec31286050522216c087873e83332a445a58b4d005e2d6c0cc8b57150201241eb8b5313762d6429c842102c906666ff8199042a00bc5ad855f1ece15742aa8f17108635cc3dc8cff05b217ec216842509962d3438683e513321bcc30c8b591d0e3a44320885506823d5c5a5804b07f2030c3d48049025233b46ea8fb31f0e1c3c0d28d87108a185c10b811307ae1db429c84210f220c84285850d05aa092c085845f098a05d44638411064908566ff819916b23d5c78b88431ae61ee467f82d90bf610b421284cb169a1c341f289990de618647438e910c8221545a988a100922d2c0948ced1baa00bc7d98b5b1f0e3bbc38781a51b0e211430b82171df6189432a860510b220440aa8f5b093614ec148833f021e214478585231dee029c0f3cee308423b620ccc9a716a5065e26287be82cb029c061833f10a2092c5ab819f010e0a444ae836b005208820aac7670b16169a089ceef1df618943028ed90c5a2d5a087c85b16a62d341d7896312ca1b7432e87af11ea1a6c26686b881bb2124422409f949e1fda017c02f169a1c0a01fc097073a0e32017c10f007e2c8438b87030e1e1c640d283d7005e097c04f8b210f0600fc38787031382043c38c8717005e097c10a81a505562e8414f82a701ba2c84017830281bb2d6413383d70e260f9c08980dd05360a7451a81650f5e265c26285da82270f5c38983e710b61a6c51a87af098e131407d85db06da265c06a83ca813f186c2e2809f16420c0a04fcb590e261c2c06e83b2805f1c5c381870f0e32069408783d707ce027c01f85630b620e9c0cc87a3005e1c6438b81990f462d4c01f810f03262d6453b8adb0ac60e9c2d8870f0e0600940d289c100920f5c1f3878316420aac5d0829f053a044c01f870f0e061c6438b81990f46158c0d283e706560cb4132838a82270f2c1e6872b018e14642c0851b022611fc39184d1032d044e51a811301b20b4417b88d102d6289c331824d0a0100be4ec865f0dc6060c0be804308fe26f43a8875f06561344178858107160d2c2ed8253005e208a089c1c90226055416888270495066601f810f03262d6456d8b210f06139a0c9c04908420dc433b8192821f1df45ab409f84321c0c5908783007e27040cc877d042a0f5c087870f034a027c01f82ab03320f5c3be83e70f062c8438781a503ce1df401f83370655079e0b2829d03ce269c5a941e796b211d438987af10b60eca04fc61b013e291c2818adb120a2d640f383b2843327dc5a641e781ba216a04fc61b07ce2c8451a804308fe00dc0f384e909a20ca419e80a1013e19ac47d8139026a03ec1dd829b12820b4a10ac3d7074e07fc0fd8503120a0eca0f3c755074e0cf421441998efa2d5a0b2c0cb0ed905660618158821b2d2c061837281df20cc12c403f807e1c0a033c3e70ed900fe3c1803f13822c843be8b0116ae2d6456d8303004a2d4c53b8a6d00ce20cc4b48003169a0a743c286a50432269c74f8f1709ae3d542508edb1ae61ee467684550bf610b43868dd51f0e3bbc6ff8983099610946c383c713321bcc30c849f0c4218143c4876f1df63c3c42c88110c6203bc1eb804907ce012c06188f9147a191442b850f0a3613ac53d81fb0ff607cc05081750bde276a077ccfd108a27cc390849b1eb63dc47bf857108da0e144bf840b1ef63dac7b382ef0ad21d5405081de80cf2d2c025810c807f1e0c07788330e66045c39a8f1716421df45ab84a11dde3b6c6b987b908aa17ec21685a11baa2d3438689c10e1e361c1e389991bba00c42fc861107e237fc3798619093e188458083d7115a00fc33d8f87034a3a1c4158e911df63c3c42c8409042a2c843be8b57169a27045a981a50e2e1e0c58083d70e2603bc41988ad007e19ec1f380250682108441481b1053a1c2c1dc81650f5e00e43a984c500ce0c3c0cc406796421df45ab8b4d13821c3c3c18833022e206401281a51602043c34e8a6b09d62a3c0f383e70096030c51e821d00ce143c088887883cf087c1038649057e079c25585cd04460be439787c9131e27bc201845904362d5c1cf8980843f1ed440142159f620c0c7ab88110ece3d6c24d872101a63a9c74f8475141d081e477821f0b7903be3be8b57169a2d2c02580c3012a28f407781a483cb07940f982ab0dc617ac3cf87c8829313ac3a98a6a822b1ba416e824a82272504476410f8e06) (ReplayFast.packedGroup 6 0x11f40bd870b14d214ec22e403b9e1611ac7818f0512c625f44bc803b108901660c78b4d0ef201240178b5b106614e41eb842100f602040b48291014e092415087d7148a0164586850b01e61f2435b86a680f737fc6b9818f19da11545a6870d0ef21c3c6c383c713321bcc7438e9107ae00bc5ad85391e2e00e467e811710663ecc7c3807b134e018c74f829110b603844378aef1bfe35cc3dc84550bf610b421284cb169a1c341e389990de6186474886410c123bbc250862109fa196477d8f0f10b2102453b89af0842012442d809b12fa077424d86cb1ece138c177855f082a1d1c4f4809f08f903863a68679010e113a03dcb4d0e320a446ff8d730f72063c67684550bf610b421284cb169a1c343bc870f1b0e0f1c4cc86f30c323a1c74886410c123bbc25086211e2e3d5c302811709fa1ffc0178b5b084214e41a0804907ce00e467e88331baa3ecc7c3885b00f63d9c31786eb1efe3dbc40888591e1e3bec32c821701a621147538d151a2604f474f813b152205a404380a704920a843eb85850d020284324815f096a224c41785d8813f05ec217409b935e14e46ff8dd5108a345468986ab02d2021c053867f0492278c3eb87b10d0219d40d8407b8a72138c177855f082a20c424189308073063c08b802f16b60fe401c8b5900f6162c471873701860bcc5a98b57061e259a03dcb4d034a00e45ac84d71eaa0fe46ff8d730f72063c22a85fb085a10942658117169a1c340178fb316b63e1c78b80c300922d4c74389a70e1e180474f8d8711ca0f1c4cc86f31d22182403d803916b2063c0178b5b16a6269c74f8e871bfe2d343868d7308aa1de43878d87078e26643798e911d4e1ee426585fb085a109430088e50c12030c78b84d7135e3d5408b85f90b4237543088fb31f0e2bbc4cd82850312079c06983ad0cb216042f18ed907ae0664043810901e501ee5ab8edb0602040c4158063013e3b8c50f4063934e13f42cd4039969a00bc5ad804900c62d3401c81a480c72d5c29c842107ae059201cc18f005e2d6c04d82a9022200e42c5833f16b6030c1f18b4d06820fe402589e101c500e60c7809b02120a8c1548d730f7237fc22a84cb0bf610b4212802f16b63a1c3008b4d0682030c78b83f910661de43868fb31f0e3bbc3878d87078e26643798e910c82182403183af09e218847b381031db220ac77d8f0f10b21024148807f0cae12a431786eb1efe3dbc4088f570e2e00e4336864903bd00e609080f501e22d4c01c874e80c7063c0178b5b169a026c08882a90682030c1fc804b067e27840318eef1ae61ee46ff818f08aa132c2fd842d084a00bc5ad8e870c022d34386877916a61c3c6c383c713321bcc74886410c12026c084811100f63b644158efb0c4a045c27e82a305520d040248f1710663ecc7c388a1114e3a7c04f8ea71ece034c77186551dee216438b84090d96225c24d829d1e16216c4b283a5098a19e2031c113169a063c0178b5b01360424088877916a61c3c03d811709fa35cc3dc8dff08aa132c2fd842d084a3a1c300870d1b0e0f1c4cc86f31d22190430482a305520d040248f17009620cc7d98f8713c203843b283d300c62c342af855506fa1a7c7b38893098a043c2ec8f5702d626bc53b8aef0b521bb2031cb5307f2012c5a68fb31f0e0e2c1c689db05de0e840ae8f670bb2043c2628f57028e286c21d84eb00c607ca070c04b005e2d6c0c78b4d13c2026c08481110ef22d4c387807b022e13f46b987b91bfe115426585fb085a109474386010e1a361c1e389990de63a44320860901863c5c4198fb31f0e21dc07986e901120384586855f0a1a1a7c7b3845f021e1b8c1358f570f9213fc3e787d515122a3c2ab87db0bcd03861fc838b0a220382089c3e301c5040e010801f0032030c4ea40e3889225340ae88cf112607a203dc0c307f223e41eb80f300f60d8c530839105c2038618d899702da29fa04dcb4d031e00bc5ad834101860fe402588330ef229c40e281590b160f141f181c301362d34081812501c2038c34d82010742044a04dc11f0142026c2d789e10892147c294894d02ba018c44985d9043607e20e1cb5b038a0fe4061804b14e22d341a081c300962d34081812501c2038c41d869b0aaa0e841c641c3823e028404d868113c21f5c4a6883b1126208a0acc02f16b607140c7811716a60fe4061804b14e213f46b987b91bfe115426585fb085a10947438601169a0d0478b88330ef21c347d98f8703323b6424f870f1b0e11dc1e38f6713321bcc10e8103024e04940e283f90186012c5388b4d068220ec0e18555061e0e340ac83a10781070e093812507f2030c0258a71169a0d04024883b0aaa18ac1c685110742070c20e8429099a1eec275824b14d61c64211421d823e028434087cf0faa043c7ab8717043a236c33681de843b26bc4d38a1b10de0d4c34e84ac84371134016411386fa0e32087ce871db220ac7488113021e166a0e2c585051106661fc80c3009629c44198b4d11c60f5c2c2870f0332047c079809b06c60d94530802d0f760bb449d825d0dc607120ccc3f90096040c09281271076057e0af8555071d063e5fe8d7319fe0b646ff8199031e2d343868e8719da0f944cc86f3043600bc5ad818f16ae14e45a68b4b084201241eb816484372d5c2508eef1db635cc3dc8cff05b2))) (q (ReplayFast.packedGroup 6 0x214435386e9048e0b2c06c805706ce197406b41139d6606441938112827329dc4d789f10ba60b44432873d057e19dc14a8139049500e653b89af1a2a344c3ba80390d562bac35441479d660d5c0c8831f022504e633089f102a6149c2f8411f96ae298c2c2858100920f5c1b88539023e016c10c8938823f2144374824b048e0f2c33483e1023d047602c8150821b0a9411888f9033e05f42f0885682131e0c3ef4059805e1c5c02c81091322043446d8b52821b00bc4c8848b057d042602c8717005e2d2c05580591696012c071812501ea2d4c50d84eb151e2d4c017848b0e2e2c2c3bc81a50e320afc00b840f0c6a193408e82110faa1f3c2ab87db10b902ae1878b531152236c207863502de23c202cc02f01561de4327883300b2032c0ef405996ae016418783d707ce0f2a02cc779005e02ac32788330d022c2c0f1811701c6002409280590186032c1a288190dae264c0cd85c104c208dc119887b06122d4a02ccb5300b203d401780ab16ae1de458588070dc60f5c47c885703de042404380f280b333f478b8edb19da15dc07a870d005e02ac4208d871b1e052c2fd842d01c60ccc5ab810d1bfe10942c5820d13ae35cc1e389990de6186424f871911063ecc3bc864f10661a0458581e3022e1cd44038dd5135e3e1c53b89a714363a7c50589ef107a3d9c7438e9100b23b8c77e88e10c4e216420486cb09361a144be88450d4a21ac3d587a713c504360718125005e193c41980090666001c0868a62824b26bc5378a891451043606180cb068a206410340ab96ae2d2c055830f11f102ae676857701ea1c341c3814b0bf610b45a5812919fe3b6c6ea83b70e1e1c0c6ff82031b0e35cc21286f3108a0b1430c86410c121bfc5a980e3005e0ccc07a8b570096051c2c5870f02063b6c5858f87134e26ec4f984eb034a1c64771801711063bf427e8fb30c4e238474f85850b02162c02583ef00922d5c08180c31db63c5c47c88591d0e0c1c204897d0156126c36583f51ece1dec373854d017204e4086801d0249051e0618a62827b127c311413b8dce04e608183d70cba107408683fd0495049602d8a60823f0cec089c2b9097104465ab83d7082e1cb43da87b1059a1a9a087cd7308a904360cf817f0fed041653180c9054103d65a6870281e327c44d985d281c700bc0c0833281373ad40c488b51166026a070c55b0552100206ec6d30ba90266183830d0131027e7ab8b591f662d6c7728efd1e1e216440881551eb6126c05584871db1026e33f85d280f70a9c1f4402f80f600bc5ac8739020a1624181407b80f600bc3bb407b80f61df2047cb4b07d6030c37a8f771ef2274c3ff8495092e1bdc3e9810d0556232203dc02f0e7200bc2c48b5a80771b642ef402f8e061c3c5a98b4d005e069201cc5ad011d00be03d8b59134e3a7c53b84d7135e3d546b987b90bf20bd42fd860f1b0e00e40a88dff005e2d6c01d8b5709423b6c2b18b4d0e1a3ecc7c38eef19da0f1c4cc82c1084a0fc453c849f0c423c5c1d3804907ae181404d809f1ece18bc3758f7f1ede204442c8f0f1df620f40a68cfd00960a940fb8426813f0bbc0c1875504ca276204dcd151a261dd43558139044d023e5ac8d151a261dd414b86ab147501ee01c802f16b600ec5ab8193169900ee01d8b5280ef1b24352403b9bfe00bc5ad8f170072158c6b987b9169a1c347d98f871dde00ec1d78849012e00fc2a28a450c563b647b380490cee1c3c6768d870a560bd41e385fb13320b04212807706e205f45ac8f5504de135c4d382a51d3e29e467e849f029a18843c486050ede1dc203bc563012e18ac33b83e7011e276a01dcdff005e2d6c1f38f17007600e42b18d730f7217e45a6870d1f663e1c2d0870f1b0e0bd41e385fb133201ec5ac8f55135e135c5778a77134e2634142818d1d3e05ac513809b0cda3a1c27f81a5137a271403b8ba104ca0944288865d0da101de2d883e70ac63bbc30d865f01f2200412e8ed905c20bfc2c08076813701ec5ac89af00761de44c687b1036101ee5a68049005e00e45ad87810569018e0ff806280ef23ec1c588c304d20e844ec40638742151a01dc15100732ff45a9803b007233f46b9818f169a1c340178fb316b2269c74f8dff0f7233b422a85fb085a10943878d87078e26643798789135e29dc53684cb14f23d5408b8dd51f0e3bbc7438e910c123a9c02c84911df6189432a83cf1e2e21640d988110ef6126c390899b0316062435282bc80b3375430b80dd00c500ee5a98b4d034a37fc6b987b919da11542fd842d084a132c5a6870d0e1e361c1e389990de618640178b5b07ce3c5c01c8cfd1baa3ecc7c38eef1d0e3a44320860900b23b644158efb0c4a00ec1d7884909e23c3c4228f6710b2185c03b403b969a0a440c7811709fa3bbc6ff8d730f7233b422a85fb085a10942658b4d0e1a1c3c6c383c713321bcc30c8e871d22190430480591db220ac77d862516ae00bc5ad83e71e2e00e467e8dd51f663e1c42d807b134e018c74f8ee30caa3bdc42c84090076126c3658f6709c60bbc2af84150e8e120c23e838b0dc605ec050870b0fde04045038857069901ee42d8dff1ae61ee422a85fb085a10942658b4d0e1a361c1e389990de618647438e910c8218245ab802f16b60f9c78b8fb31f0e3d5c0878f6709c60bbc2af84150906) (q (ReplayFast.packedGroup 6 0x35431e40d18eb61e62067c059070902e677b818913f502ae31980a908de3d9a04fcf5b013d02a64088630813f20447b8409b9dfa3c4204ccefb0c49023e77d8f108017002c30740838c1a183a040cfb10c7101ee7d8875680ef3ecc31c405b9f66180a02ccfb30ead015e04485be80a32e44337404d82ee152a022c56500f500ee2c283f280731cb45ab402f94ea0d52013c6c7007500262618292800f001c5ad802f16421e0c2898921138212dc15f4007805e0024003899116a6152415f4007800e054200bc7030d361c52003c04d1ece375467f848f0bf216843088e870e0635cc16c85fb085a14945a580271bfe109430081290e1a005c3798e910c8218240038b59019e3e1c004802f122e3ecc3bc859f1e2e3d5c67680390c2e085c311860500a2001c3818b4b004e00bc00480450b0a245c47c830702062d6429c83d70092012c1a080c3010e0cfc05380f313c21ba409881970215014676c8ee31dfa3c3c42c88111ede18dc375808f1efd01360038b4b004e00bc0048b59122e0fbc06186f5082a01240618291082e0cfc1d886e9049608d411d82dd033a1eb2022ce8719fe2d2c09487031ae60b64013870d002e37fc3798e911baa123c2fc85a10c2217ec2168525084a18040038b59019e3e1c004802f122e3ecc3bc80c30b3e3d5c531804d000e3d5c78b8b4b0186298c76c8dd519fe123c2fc85a10c223a1c3818d7305b217ec2168525004e37fc2128601093e00bc004859f02521c3400b86f31056188c3028e91122e01146768038808b2d2c0708b59082a030c0678f8700960fbc1a08e871e2e185c04f87cb129a01142718b4b01c2105402583ef0682030c3e587370dea25341f1866f0642224c09686f0808b19bc74f8044809b013430b8ced007101367b38f171db2023c15840399bfe37544228d870e1d009e5a68702802f33b42f64009800e2d645ab8703169a064c0038b5916ae002400b8703169a012474380cf1f0e35cc3dc870d1bfe0f5c76d8f171eae00bc6ea8841022e00e45ab800716b2005c381802f169a1de4419864f0d021f5c0248331004d00e602687791066193c340813f0e323ecc3d289c1007101363bc88330c9e043c5858d87041a3d9c3cd868119da17ec40383c70fae10b43718999084a1bcc300882b1d22127c026805111f20c1c01340519dc633f40d28617169a1c346b98b57108a020c0fd85a508861cb2026cb5711ce1c4c3ff403990161e7c0d84027852205a40538820802f2d5c0038b591696030c47c8017040a1c0c5a640179db62d2c7438b570186298c6ff85a119fe123c2fc8dd50c2211a4004809507561c0c08785fb085a1094300849f169a1c346b9802f16161de40038b5907de00e42c28f87060223e402581290a723c5c7ab8ced04061bcc4158e91009a3d9c0d287170e1e1c646c388450c2e3b8c00b80511f661e944e085191016009c275831d08ca05b426687af0216016c530402796b200e45a580c3017207940738107101d005e7b3802f1616012c0038f5716b20cd4190801702da1ffc01388e680a33b6c5ab8f1713e63b8c04788e6809b2d3447c830d060e012c2718953034a1c3c09d40399696030c5ab8121010204640268786804f3ecc4e0847507fe1464228400980122c843ae8b57000e2d640178049020a298c3c780c3018e032c1a28b4b068e1fd432781de80131d745ab8b4d102e0d145314007805e001c0048b530a9222a438b82d701562d2a004ca5916a6038c4d7805914da3d54017833301ea37fc67685770e1a00e43878d871b1e052c2fd80570e0635cc1e38999058210944d38e9f1d0e239476d852b14f2127c04c80cb000e229c454877f0cce3c5c0618cfd00122d5c1eb84d71f0e220c1a28fb31032014403b802680a303445858eb50902026c50682f900a202a2068c14d0d263a4475380d31dc6239c0888f66815328843094059805e0ccc07a805916ae064a04cc00716ae0c3c1eb83e70795015e017833316ae016407a810d169500e6003830f0eba1cda013cd151a261dd406880a901b9001e01780070916009c0618b4b13220afa013c0e301ea01640038b53005e269c50d87170e321dac5a582a507de012c0f7802702fa0262003c0f50092038c017811d00120ccc5ab83d71db6049402c8dff19da15dc2fc89af09ae1c347c38f17021a33f45a98e8714ee269c50d8e9f1526361c6c7814b0bf6183c2348039005e0ccc07a805916ae0434024875d16322c840038a63018e0d1c0048b5314ee26bc065833316ae0f5c41981ed0702264c11c85d305a21cb201cc7030e2e35cc0d28719078e04244cc8fb305821094300849f01ae032c02b8f55007204e40a68f67107a3a444738ea71dc6034c7598eb5121a1de41a28829010e20643d8848901b9035e76d802f01c60ccc07a80591bfe33b42bb85f90e1a2a4c6c38d8f029617ec30784691ae60f1c4cc82c1084a180424f8fb3137a069427589a71d3e29dc5ab810d19fa3c5c024800907ae26bc26b8f8714c616042c2811f1eaa00e40a68e911d4e035c6c3870d1bfe05347488ea71eaa3b6c2bb85f91b1e052c2fd860f08d20f1c4cc82c1084a180424f88e51f6613ac0248b5707ae0c1c33b81470d26034c77188e71ece03c4168872c81af20f41e583e102723d9c4738ee30226034a02bc0c700922d5c1eb83710a72) (ReplayFast.packedGroup 6 0x14fc1eb808702ce08a45a88291017a06ec0a280f683072d340c1414588fe1c52082c1df169e138c0828183169a11fc38a410583be2d3c2b081dd04522d440f486fd03be2d3c0f28b5310de2b644db84e30ac2077411485070a3204140a241e583ca079c5a641e996b2105429d810505222d34381418396a21c0a0a2c4ed02d60bec3b984e513d20b8c10941058306138c3588145004204120f3cb510e0507965a784e30ac207741148b53009212945ac89b715b229dc43788cd0ee607945a784e308fe1c520f2c9e90236097417188c50a1208bc33041df8e1e2d420eecb51000e1c3c5a741c58a1e0f1207bc70f16a101be03788848183030407b414f96ae021c0a741bf969a00dc0df41c3801a105c12541b7969a003429d84cd037e00d442880ad0e0a06dc40441b38dd2092c00082dd057e247c3248057047906c63e487c70dc619244b086e483572b6459089b706b5059e0b3836a833b001c0d5800d0625066e2c487388333119c5ad419782d21aba0cac1ff052212f4279867d04ee10320c9c291034613ec3b4405396ae0f5c029407196b626dc038418d87f6062a0c4c24b0dd226a207ec8a301fa171a0b3c0fd0071053e0a7803881db03b42e6415796ae14fc1b5414f86d600a4426879c8253149c14240e79406282c514409181220afa066c16b10e5022e58584310b2501c65ad8b010b9101b65ad8b010b9501965a8802380462d3c387403d85220632011c02300da032c35f402396421e34580814901ce021c590808b1696008c00f801b007a26dc47c830f0e0615045a986070dfa062201ec08b01ce021c1eb806d01962c845a583ef00961e345808b5902ce2d4c47c83c5012a270438186fd169a01bc038823d0c7e01a4140854312ae1c3c03286e9019a00f41548119024e04a421b87150f5d05262a689548253007c00d810d08c2053c467406d8f1a2c8409483d701162d2c0618b0116a6055c1e28177061e039c0c080871696008c00f801b03260c3c07380871696012c011801f0036059c2a6806f00da08f403480650dd2033414a8749057e2d340d289cd0292221a0c9cb59136e249438188cb031313ac5a681630e2a221c11e418185222292032c0e702ce01bc03680650fee1d4c275846482af022c5a580c300cd04a60458b4b061623e207dc54d113e232a045cb211e2e001c43f80871b8220cc3c682b31602022c0c488d700de03ec187870f061a0c1c3818d8705ea2d4c7438225014e2d341bb800b0fda14946ea8dff0ae6058c21286bb1db608f430087d905061f24340888b0c863bbc39a84a102521e542668b590f5e1c5207dc78d011623e4003808711ae20cc0c4806d00e201bc07d80cb00cd03ee0bb8695169a058c0d2811b0e6e08f427c851b00d209ec0a789d902ae0ab407d858e825327040948a6b1d3e282c06bcf6701ad03ee157859081170c2c1eb8007010e20cc3c68b010d7e1ce40c080cb07da160c0458695169a13ec0b189c1097a16e446580fb06d5022e14c85ea80db01b4045418f8d220d442b5418d907e2d320c5c95912da20920c4c291088a2d3207dc0fb047905fe5ab82cb0cb5022e045823c82f303ac257417796a21c3a075c03701d505be5ac854d082503be00080ee801b14ec006416d8e2a216c5a7413b96ae0f5c01c4007800e2d42023c13b008d033e2fb80ce81c304f42fa860510b218bc480807702b2016405cc3bd11e60e12023c71b1dde011a055ce8701c1011e05c818b008d023e34980aa808f3bbc76c8b570daa023c02386dc81733b64415871b1db22d5c36a808f0172134a055c15513f604740554165821a1efa04dc5f50ec2026a005c3770015035e41e871b02a227ec77b809b0f26035a0afc81d029b09e40a641539bfe1fac0a6c6710bf9047e0c8838312bd027e42c809e819f1b54055409f8812027a055c60510b202aa04fc0cf013e2d6206bc7b308121ef43198081070a01ec0ac883901ad0386298884e813f3d5c04f4099829a22f404c40ab920202a4070409f813e02ac03b811f07090386040815901c1047e02c815901ae11bc7b3870881e7216408f89010e123dec31980d702a5016e3e889fb01e6047402d4155894205320a9c15502a60e12079c4a10279016e302885900b5033e3de863300ee0e1402c84d702b1016e48080a900b6056406740d18aee0344079415d8cca123c36740d79f02035a02dcf7f00b505667bf80d682ab3e1c4fe40779f0e01da040cf870101054e7c38574813312ec04c4151893e02620a6c4bb0c45052e26f849080c707ec031405187b2014201dc4e10075051e10a8b4e82732d3c6c3813882773bbc25086d482731c34341411b82f2046a098c26504ce0e2a096c195023104ae45082c68253228429a411f8c76268208ec4a10be9046e0b1827281df03bc5a541178fc21c1a089cb4f03fe010c0f9404589b20112088ca91145227fc501871f0969043e2a482be821b2d64262845b08c203fc246825c821707f4145812a8213083c15b410785de157c23e41058906187c12e40479dee0e0c4fd40418eb2046c0238041047903ee13d80fa82071a4c3b781910706257c3ec40f580621b7c23140f38aee16d2078c6e907ce0f2a073c00716a1038e5a583eb0de9038603d838481bb07fc0fd820103fa0efa06cc17b090a11f2068c0d108a9035e7c3857081a7)))) (q (q (ReplayFast.packedGroup 6 0x66405a82950496006c00c8b5716a20f5c1488087036201c401c81b5037a02bc0588877169620cc07585c1095e0632089cb57085e0192067c30f00cd02d626e8b5681232d5c2508eef1db602742eb89c51346033a040cb570a7e02440a2808106ea044c05a857e82272d5c0a283750d4e1e42082cb57010e14fc1eb8166818f05ac35a40bf87ae03f4036407d8dc61d0c0894075852207fc264405f845a01d405f807d0a7e059c02f408f84e2292a039c0c700e502065ab83d7010e055a03bc0070209016e2c4819c80b3016403b80808017023c005805a807300e40b940238e06008a0c9c007038504760c98b4c81fb047407e8b5a829314fc0a440fb8a7e03ec5ad41e58ac60dbc5ad4071948601c2032c06516b5077e0d8856683bb1574005897683a71fb42498688837706c40dd41cd8b5621b412141c5920202e6317807702b2016602c80b8837703cc52e41b79b0e2d3c00383d080f7361c5a780071b820dda02cc07b001601620a4c14916b506c65808b5a81c3002c070409f8016027a03bc00b00ed06ae00583c28337002c18b4189901a2d6a0c1c94516b505ce4ab8b5a82db1e345ad415592e22d6a0a7c92516b5051e00584f6828b002c23841418016297a099c00b0b29049e00589a48247002c2f9411d927e2d6a08cc00b05f903fe4518b5a81ef140c5ad40f385862d6a077c7a316b503b625f8b5a81bf002c23940db8016148a069c92116b502de4d88b5a813b26dc5ad409180161482042c9cf16b501865ad8797123a0182034c71d1135009641986490f8d008e387816c80172d4c0cd800b11422d44590802316b2009400e802100d22d3c00380850a3a1c0c0db8534810b008c5ac853b004a2d4c0cd800b11422d4459085350e0613343828b4d01fe0de2034c70f16a100965a880690dfa2d440428025000e008c5ac853b16a6066c00588a116a22c840b4809d016e2d445a9800b0112021c5ab82df07ba024205bc00700462d6400681690a76061431f86e90e6d02765a583ef0096010432e8535034a1d4a042c703169901a63878b4e804b001c0118b590a762d443c68b010196211c06180c9018e06043f98b4b10a21c0c38b8719169a05a438a80f3020a06c448f823d00fe034a011cb510f1a2c045a9819b0016228459089b70e1e1c0c53b85b303561c5c38c8b4f169a05cc46a88dd16ae001c1eb818700721bf404382d101da030c07786a680172d440058b4d0e05002e04e8b510f1a2c040128b5903562d5c29f83d7010a002c5808b510f1a00945ac81ab16ae008c0ee853f07ae021c0b3804d00d2030c5a58b21030e1a9c00082bf0196069434a803905a22d4c53b89b70522097432e8003006e1c8c0e48aaf101a0f740e6867e813b2d3c07b406996a21e34580802516b206ac5ab81dd0a7e0f5c011829114c6146c0a7404d855620cc5a583ef0186012c529402583ba0a445a8853b06821c3c5a7811d009a0f9c05b8b4b0186012c071802505560c1404e819f030a051c06f80db04ba1c0c0e287cb0d360b841c98585074100965a8870f169e02dc5a580c301c60774006804910a200940b482910f1a2c8434a81a502462d443878b4f00161e340d280b7009a2d2c06180e307ce04740ee800d009221441a081690a760a44580822b030e25740eb8b570dc601a40d584410f92097408680a104fe144408c812706f9048e374824b140203c44d4863f01ca18f205bc04d07ce04740ee800d16a21c3c5a7804910a200940b4853b0522002c3c68b011066069438b8719036204cc115818712ba075c5ab86e3123e06ac22082e101420e4405b8122826721440ee853b16a21e3412581b305be05fa091c1d308b9013608e81dd001a2d443878b4f00922144148800b0f1a0134419839b11160694371896107ce1ba412589a9024615fa026cb5316a21c3c5a7802503ba14ec3c68b4b07de030c025813305561a2c182809d030a061c0268b57021d04ce5a581dd001a2d4c5a8870f169e0124428800b034a1c5c38c8133013a08ac0c3895d16ae1b8c21a833882672d443878b4f00161e340d28b4b0096030c1f7811d03ba0034024885105222c04182811904c602844b087c70dd2092c4ef89a9024502760ee800d16a21c3c5a7804910a214ec374824b13be26a4478851b0139048e28d8140823b2d443878b4f004a0a4459080f31696030c0918579034a216a079cb51164212fc0d2885a801707745a8870f169e05145a6800b020a2d640cd81dd028a2d34148822916a629dc4e0800b01e62d5c56c886f119a1dcc16f8b5116421c643878b4f149a14cc513830f114e046c21c88b704ba2c341f3832e820b012414882290a761ac4006837110a20622079c29104522d4c39382db04fa014a005ce871d3e37fc0ee8dc103362d44082870f1b0e0ddc0a282f50fda1094472800b08d218045a78b4d0e1a35cc7b3822916423c5c00d801d070604cc0798145169a00dc00e81dd05222d443878b4f0452060c2c08585023a2d4c5a8870f169e05145a6829113822b6453b886f0e461c5208ecb59037e075c262802f026e19aa079cb571db61c9c0c382310d262d647aa8cfd09ae1a5c0af871b02aa27ec302811d01e625f4676856e83070b7c0a2819b16a62d443878b2103062d345a7829110b61c520c1c5050a6505165a88702820b060c0ee810516ae) (q (ReplayFast.packedGroup 6 0x21a44dd806909d6069a03bc29500422d3c02583ef13c206aa037c0070c2a1c0c5a6865d123e002c06a823c80b70a5442880070a76075c06d891f04d61a3c08a403980422d3c0018573052a012401c822b0fe100e614a8146802f00845a78f57002e00e2021cb4d099a29dc38283690159007615f806f003a2d3438140378fa2026200ec021169e001c29d81db04520a541488169068223dc0eb80770092016c00e8043006e21442c280db005e095412782eb05da1344497406f8ae6000a035c895067e240a032c021169e000c7b389c5138e281c50582851696164c29384f50335017e5ac83e700422d3c0038003045213d42b1824b0c560b9c04b896d12b223ec0c5810102361b045138128806b01ec5a780071b82361c67f815d0fda109424986010bee3d5c302853b169a35cc00b870d052205a452786971ece010442d881d029a274c01a404d96b226bc0018a210099017638d89fb107a038202dc007001a01240a0404d95c60a1201dcb59068204840b240358b9e02e2012cb5300062d644d78a7710de1acc33f8285019a175a010cb510e1d007e29f8880802314ec20a801f00222d3a00fc70f16a100665a6829100061e840e04011969a016c5a88017169a001c5a9800d09c6105c09180490dd2064c00080111352114c22581bf134e1c64425801904ba05ec0834019800e05a4148801f00fe015411e850d050e0134522401796b2001c0358b4d001a105c20a853b16a22d4c00b8b59000e01ac0998b4d0a7601745a88b53052205a45858549006a0064010807f00aa08f43c7891f00be0afc01280e2806b01745a68b59000e2d4c2a4806b0266105429d8b51052205a4032806f006a0c3c45488a10092064c00a89a9169620cc327813f01161a0420788970046015c37d403596b2016c003813300de2c2c1a084150a760a440b480e7021e008c40389190c9a04345a587c10f8a00ec3fe80570d8a08f200bc55f0a8a019403e88a116b2105420b8007001a157c29d8341026607742a2807d00b60a4438c80230906117416881111696030c1f582e5002e00d45188193062a02c41e5407d89c61ba43a382ef07ce03640c5404d8266012402681930d020054361406f8f16043a035cb510ae6017202fc0c31696009415f405d969a2d64003829102d22d5c00180870a9a017c0b7823d00ba1e1a032cb59099a1c140df848280bf072c5ac4053845211e43e88ed903220e0c05e40399ece0712019c60500c9000e0018b4d16a21c0a00dc4570311002e38a87030391000e02f8b57012a2d2c5a8883300362d5c5a88b5300be22a4453803914ee024405a8b4f000e041409d82d1010216042c288a1135e014c035884b0706000c26b8dff00f637046c3809519fa05743f6842503a6012474f8b4b1e2e23cc29f8291010e3d5476d800b16a2192415f400b8d0201bc28b850d014e02bc74388e50e2a1c0c03a803302d61c6c2eb800b144e3d9c398844709c611f2037c241047e0c4408b406b969e010c0ff8037000e14fc04382db045205ac12085d7005e289c035813709a21b6c0dc84b880a702d45a7805f00922d5c00d809516960204003853f07ae021c1b5810505222d44029806f0f1e1434053883300fa006c05a8b4f000e2d5c14880870a7e0f5c15d836a80fb1a04050864f0c55017e040801b16ae02d45a7800702760b4429f83d7010e0dac082829101222d4c01c8a7716a21c5402f8b4b135e286c381804900fa014c037878f0a1a029c4198001015e0afc53282bb0d0101f62758b4f000e000c23f807d00ea24ec0b582ab0bae27ac33f864303aa1f0c3c787e50481017e00d8b57016a2d3c003813b07ae061c5a9803916a2017c4d38a1b09d6012437481a11129020600d8b57016a2d3c003813b0a7e0f5c043836b030e020406080b1016604641ba857e8183137405340b596a21c3a048c01b16ae020e5a8842100e22d3c3874071800e0124053872680732d4401c8007169e1c3a032c88d017100e600d8b5716b2061c006817f09ba092a00dc01b14862d4200dc8530122006c5ac8b570cb60b3c04387870a9a05a41488b4f000e08f402e865d010600e40418b57010e006c5ac8787052205a42a68b4f000e08f402e865b059e133403283d7012a030c539807080cb2d2c07681a50e16019201cc03901da06940e340399696030c01c409196a21c3a041cb57010e006c5ac8787052205a42a68b4f000e08f402e865b059e0f5c0658b57010e00a412e806480e329ac38a84eb110d00e65a7801b16b22d5c32d82cf010e1e1c14881690a9a001c11e805d07ae2d2c539825d00c9006e5a8809d16ae021c1eb801b01fe01b200dcb5116a6027438c801b114e06645ab8e8707ae077c03680711b8203f401c80d3128d00e66ff8b5716a6025467e848f018a020c23488a100ca2d2c5a888331d3e229c78b83d70522021c76d8eef09420e7421780cf01f2187410480cb128e05dc34a864901d62d3c6c38d7305ea16f434b87ed0686207407a815f01ad006e7438b5716a62d4478b83d714ee1c646ff8291010e3b6c0a781550e2a1c0c38b8b4f1b0e01ec0db8d7305ea001c38684691b821fb421286010226006c00e8037004601d47aa816b02b600e40008865018233f434b815f105610f4048403996a21c0c5a98155169e1c54089807502b6053c2758719057e) (ReplayFast.packedGroup 6 0xa440ad822b048a067c0be8b4f08fe139417083e70b62037c4fc858101ba07d200cc003001615244538a1b07ce289c2758021169e001c000815b033e08ac14880191baa158c0be877308fe046c2d8899d04ba02ec288813104ae07d4267853700c50066001800b114e286c4f68dff06fe3c5c5118a251eaa2a3c4d38e9f024a135c0108b4f0002105c7b38007030e3b6411585491dde218c6e081b700f6006474f8b4f000e370403d8d870006261c4c289270029006600c8a7700422d3c148801d0112001c0ad800d099e149c2a781e1035900760268021169e001c00181cd0fba1f942ab8024803337ac52d842507e229e400b86bb0fb220f40a886050172240442c8e87008d005e6c380d0802b207c7828a5b01a2109435d81d30fb217dc41e8032801b000c3598116800300845a780070522000c00588a71386000400880490496029c006807900e62d6402681cd0142286c0928a8f002a27bc4f583f70fba1f942ab8024802b2d6453b8003050a031c2a9401180920ba2005cbfd00162d34381400b80220afc0058b59025600845a78049000e1c3400180171bfe3a7c26b8f55052a370403d8d870e0635cc17a87ed084a00745a58cff0d2e057c00a8f6716962d3c3868295000e000c78b80190c0a3b6405c801f1029005600a84170495007e41e8b4f000e361c04d84b10155007615f81711096000c0058b59002e37fc0108b4f0e1a001c6e0870305ea35cc6c3801d19fa1a5c0af807b0fda1094008812b1d3e135c4d78f551e2e181400f81871db23a1c016401f90660afc324817110961c54381800b16b204ac0108b4f0092001c1488003002e21bc53b89af052a092c0178ed900722334391801f00422d3c00380870a7e0a5437483e714020b9c03389590b0a160401b8681007601ba017c00b16b204ac15f82950dd200845a780490006005c7aa80111e2e18146ff870d000e370438182f51ae6361c00e8cfd0d2e057c03d87ed084a074c74f84d7135e20f41f38a010b0a160401a8021169e001c0058b5902560afc14a86e90092092c17383e712b2063c419864902e2212c33682910e1a000c00b8dff09ae26bc7aa8dc10b3e24641ee8057005e0afc0b8884b00061634585800b16b204ac14a86e904960b9c0108b4f07ce256400b886f135e3d9c032831909c6157c2158447009e09b423e85bd12a2289c388828509de24cc0d4841e805f038405588ff142200bc6ea4035806a2164054805902b224047b384e30abe15143a386a1025e017c5348361014a028a01dc517048d00e649a892b07b900de0178002806b3a1c023402f845200bc121401d857e000c0058b59002e37fc010807b169e001c6e0870305ea1fb4212812b1ae600443868e9f09ae26bc7aa8171052a361c42583c702be3c5c3028e8700323b640168e9f00422d3c003829500323b6441e8e870e363c5c33680490006092c3748a01002a01ac2c285811ece134405c890110b2011c04d8b0b0b1a27ec39a84fd03c6042c00e402d907a1c6c324866d00422d3c0038291000608ac20b8f670172240442c804701362464585858d13f6015c39a84fd048609d40f1401d8746024a00cc18714c100460108b4f000e1c346ff8dc11b0e00443818d7305ea0f1c0af4011857e000c0058b59002e04ac00c8dd500422d3c00382911bfe3a7c6e0807b00061c0c17a87ed03a610943c480111d0e1c6a00cc021169e001c6e0807b1b0e37fc00c842501a21fb200cce8700162d640958e9f0f120afc00185731bfe00840db852d14f22d3c3868295000e37046c3871b0132052c01b882b023e3b6447f818714221c0c6b9869714c233f200bc85f00c100460298098801700640058003003a15cc6ff8021169e001c6ea8dc100f61c0c17a8e870fda124c212860100222d3c0038dc105ea1aec6b981390bf900460088eef0b3e005c76c8082802300442508ed91056054200ccb4d0e05005e415813c802317dc76c842100e1002e15f8003003a15cc0108b4f0a7605c4425800b018603244238b4b03021c0c3f98649169a1a040b4802300de0a54428805b014e0b24413400b857e00740b8884b0e0600445a68021169e000c2b9864910661a0400b8585052a012442880070522008c336834102d214ec00183e700b608ac05386e9036603c417382dd07a6247c0748919136a002a00bcb4d0071004615f80030ae61c0c5a68b4b00ee000c00e8573057e16143818021169e2d3438680071b82375417a86bb1ae6361c67f869702a62d2c6ff807b0fda1094743816905223c5c29d82950092012c1f788510082008c00883070dd201c40c980a70d1a3b647b380db03ae05d4415814301f209744b1801702563a7c38d89fb0136027c2ff84b112f9005e5a58b4f1d0e2d340b48dff0a7600d401d812c802300845a78007052a000c2b9853b169a0a440b4804910a21c54021802313a62d2c1f7804b0b0a37543868dc11ae6361c67f869714220bd435d81531d0e37fc03d84930fda109430083411e2e23c447c83d30eca3b6400b88a100223a7c7b380190322258c02888511352192c12580a7005a114c0e840519eae017200ccb4d0e2a001c148802302d2197400581c701ca13140f88050802f00845a780071d0e01ec6e082f50fda10944158b4d0e2a05a40018019098a154447f80ab0136216420480170256))) (q (q (ReplayFast.packedGroup 5 0x2006c001003e07941c6400196a200e400b8001169a005400c8b5707ae00345ac84c102d215340158001169a05a41488b510026023401e8b4e80571d345a68291005606ba006cb51005e000400c8b51002e003401a402f8e1e2d3a006c013005e2d5c1eb800d029200cc4828031001500d62518738803300b45a84017800a2d4200acb51000e2d3c387400196a200040168b5680032d4400280011696030c3db4001802a2d440008040802b2d5c5a88013005e005c01c80370029005e5a8870116ae00645a88039006a005a020c3d707be2d2c18580670e72032c4798016807b00f401780870ada03ec3284003851a082c09a808e80030004001403b800202fa01cc0011485006e000801a806f00040424035800206ea019c00100d900c600080fc805f00040d8402d800215ca013c00103050096000816c804700042e1401f800203fa00ec00101ed006600080ee802f000407640158002150a009c001087d003e00080b6801b000404e400b969a197408e400196a2002c0008b528017162439c40039486000c21f81b101da03cc2a1400596a60006001857300022d3438140018006002c4538863138600845a780071b8206dc03d82910002004c007822b030e105c0cf815b1db23d9c00f8021169e000420b8f67000e061c76c819f0456003c00982910006002c2a48eef114e370403d89a71436049474f8a8f002a21441b881d7024e117c0b08dd511e605d4381802312ca03e417a870b1bfe1fb435d81d3000a3a1c78b84250bee239434986d5013e1ecc77b89fb0e361f646f5859d0fce155c00640158016229c50d8a8f09d604944d38a7709ae00845a78001082e3d9c00381871db2056c0cf822b0522000c2a48eef10c6270c7aa8019050a154c2938ae900aa00746ea8dff1e2e0054518801705c219740e487290965005e0108b4f000e00040c3800b1386000c00c82850a4e15244538a1b09d600746ff807b1b820f9c7778ed9082e3d9c26b89a7024a2a3c7aa8ae91baa3c5c00a80170fda10940e986bb1d3e009400588a714362824502887503d6000c2a48021169e001c0c3829102b608ac2938245030a022402a8a8f024a29dc0cf8863146217a400683f7014207641c883a912ea19744ad81c9004e06b2012c37f12523c142fb86050172240442c86d502063a1c472401f96b23d5c29d885106e2049c22f81611baa23cc0ba87030d3a008c4b280f905ea010c38589d30fda1aec53582e11d0e13ac5488a8f0a4a3a7c30e801f1462179434d835d039e0d2200fc003130e261440f8f170062177402e40159d3e2d3c0038dc100f6361c0018985125a005200ecb4f000e) (ReplayFast.packedGroup 3 0x7c21780010836021c1eb8b51002e0a443e680eb005220dc065873b070100260098b5080072d440128001008a0f9c0038b51002a2d6401d800909b62d4c04383d7001615645c68a47003a0034013889d072e0dec1688a7702c6262400d8003032a289c0848b648017000435f80c316a2032c1f384db0616021c1eb80170522002c0ad8163002228d4173862b0f9a25b4050883702f1002e000803f000e2d4435f80cb008a1ce41f380090346136c185801700920a4444e800b0002068c5a887cd0df201d2005c8fd044a0b9c31588fb04b60d7c1cc89bf106e127434a800a802f00145a580c3005a1afc5ab4015832e)) (q (ReplayFast.packedGroup 1 0x2d34370400196a200145a880010b462d5a000cb51000a001c00a8b59001e0004479873880030004003801516b2021c1eb80030012008c293889d02c6) (ReplayFast.packedGroup 0 0x22d3c01040018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88004000000008008001000000000000000088490000420000020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88004000000008008001000000000000000088490000420000020000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88004000000008008001000000000000000088490000420000020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 53, 58, 76, 79, 82, 87, 91, 156, 171, 183, 218, 231, 235] 0x88004000000008008001000000000000000088490000420000020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
