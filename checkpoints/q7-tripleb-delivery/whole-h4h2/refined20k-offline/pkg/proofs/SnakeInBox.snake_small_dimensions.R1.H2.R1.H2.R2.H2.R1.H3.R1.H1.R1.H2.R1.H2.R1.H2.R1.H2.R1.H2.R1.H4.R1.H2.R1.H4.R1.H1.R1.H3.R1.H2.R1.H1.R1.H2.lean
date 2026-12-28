import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xee17c2c857) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee39c53867)) (.fork (leaf 0x1021e434839) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1c634c61883)) (.fork (leaf 0x1ce1dc33847) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023f47a8ed)) (.fork (leaf 0x17e2844f897) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfe17c2d857) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1a228448889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b235469855)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xea1cc1a833)) (.fork (leaf 0x10d1a7) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b21e42c857) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x19623c45883) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1a233c658c7)) (.fork (leaf 0xda1ac3284d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x19222424809)) (.fork (leaf 0x14227c4e821) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xea1a432863) (leaf 0x12681c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1722644a889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23646a899)) (.fork (leaf 0xf21d439835) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1622b45288d) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e22c4568a9)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1d239c54869)) (.fork (leaf 0x14622c41803) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x19231c62889)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x6d05a)) (.fork (leaf 0x1be2fc4f897) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x17a2ec598ab)) (.fork (leaf 0xce19431843) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xc21742d855) (leaf 0x120810))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x15e27c4788b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1a233c64851)) (.fork (leaf 0xe21bc3384f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1422741081d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x17e2ec5789f)) (.fork (leaf 0xde1a433847) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x10813f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17a2844e88d) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1be33c4f85f)) (.fork (leaf 0xf21dc39857) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1de3ac578ab)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 88 [86, 84, 120] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1822c4578a9)) (.fork (leaf 0x1ae15c29847) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021fc3785f) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe21a432849) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xca15426845) (leaf 0x85)) (.fork (leaf 0x1be27c4d897) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1722dc4c839)) (.fork (leaf 0x10aa13) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f63dc798d3)) (.fork (leaf 0x16a2644a893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea35462895)) (.fork (leaf 0x108a0f) (leaf 0x107607262))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xda19426845)) (.fork (leaf 0x1d22c454889) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e62ec59893)) (.fork (leaf 0xb614c2581b) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1b43282d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xbe15c0f817)) (.fork (leaf 0x14227448821) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fa2f45689d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13e2744d81b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf21d432835) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1da2f4568a5) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xb215c2a849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1de3ac5586b)) (.fork (leaf 0x15226444809) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d234464889)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1762cc4d83b)) (.fork (leaf 0xe61ac33863) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xda1ac32863)) (.fork (leaf 0x1d62ec578ab) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x16e29c4b837)) (.fork (leaf 0xfa1742a84d) (leaf 0x121892))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1de39c678af)) (.fork (leaf 0x12223c46889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1bc3582f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xee19c1b827)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x18e31461883)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1e639c718a3)) (.fork (leaf 0xee1cc2b837) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x17e2c45782f) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822c4578ad)) (.fork (leaf 0xb215c23817) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021f43a85d) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ce324638c3)) (.fork (leaf 0xf21a433865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1be2844f88f) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1722dc5a839)) (.fork (leaf 0x1be17c2d84f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1ee3d479873)) (.fork (leaf 0x13625c49883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d22a453889) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xba16c2984b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x15a2744688b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de33c6584f)) (.fork (leaf 0xda1ac2682d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xde13c1780f)) (.fork (leaf 0x1c22844e899) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1822f45689d)) (.fork (leaf 0xea19431845) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23646a899)) (.fork (leaf 0xea1cc32855) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2c45682d) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e22c456891)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1da3ac6586b)) (.fork (leaf 0x18628c41803) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1a232462889)) (.fork (leaf 0x1d61b435863) (leaf 0x12c828))) (.fork (.fork (leaf 0xa212423809) (leaf 0x610a212422843084)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x17e2ec5983b)) (.fork (leaf 0xd619431823) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e638c69873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1b235c4b857)) (.fork (leaf 0x1e61cc31853) (leaf 0x133836))) (.fork (.fork (leaf 0xc214426849) (leaf 0xbe16c2b853)) (.fork (leaf 0x1d62b45588b) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17e2dc598a7)) (.fork (leaf 0xba16c2a81d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15e27c4780f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e234467851)) (.fork (leaf 0xde1ac3384f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x15a29416825)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ce1a433827) (leaf 0x128820))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x112a23)) (.fork (leaf 0x17a2744a88d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1d639c718c3)) (.fork (leaf 0xfe1dc39857) (leaf 0x13683c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 88 [86, 72, 120] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1822c457831)) (.fork (leaf 0xee17c2b817) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1f23a4738c9)) (.fork (leaf 0x2022043f861) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ce33c63847)) (.fork (leaf 0xf21a432829) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x5702e)) (.fork (leaf 0x17e27c4d81f) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1722d454839)) (.fork (leaf 0x1021842e851) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021c437869) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xee19c2b847)) (.fork (leaf 0x1762bc568ab) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x16a2cc52835)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e23bc758e7)) (.fork (leaf 0x19e2444788b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1da1b42682d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1822fc5b89f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17627c4d88b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c237c6789f)) (.fork (leaf 0xfa1d42a835) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1da2f45682d) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 90 [89, 82, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1762d4598a3)) (.fork (leaf 0xc21642b819) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1f63ac658ab)) (.fork (leaf 0x13623445883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1d633c6588b)) (.fork (leaf 0xe21b435865) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4e899) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xe619c31823) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1422644b889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x2023e440879)) (.fork (leaf 0x1d62ec558a3) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xc217c2d857) (leaf 0xced96242))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023c4768e9)) (.fork (leaf 0x14224446889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e635469853)) (.fork (leaf 0xfe1bc3382f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1a631c61883)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13783e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b85f0af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1ae17c2c857) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x102a03) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023f4768bd)) (.fork (leaf 0x14227c4b81f) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1722dc5a899)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x340580a012223846010) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622a453889) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1762dc598a3)) (.fork (leaf 0x1b21642a849) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13a2444688b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1b43584d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1c22844f891) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xd219431825) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b22844c889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfa1d439855) (leaf 0x110619268))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1de33c5788f)) (.fork (leaf 0x1622b45282d) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1822c456891)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f63b4758cb)) (.fork (leaf 0x14624c41803) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b232463889)) (.fork (leaf 0x105169) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x79072)) (.fork (leaf 0x1be27c4b81f) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1f62f45d83b)) (.fork (leaf 0xe61ac32863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f63cc59873)) (.fork (leaf 0x13e2644b893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1be3646b857)) (.fork (leaf 0x1e61dc39863) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb215c2a853)) (.fork (leaf 0x1762b45588b) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1722dc59897)) (.fork (leaf 0xba16c2a84d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de3ac738af)) (.fork (leaf 0x19e2bc4788b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c234467851)) (.fork (leaf 0xe21bc2782f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xda17426845) (leaf 0x7a0d416825)) (.fork (leaf 0x10e1a5) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf21dc33857) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 88 [86, 96, 72] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(bitC h 51 0 2 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1622bc54831)) (.fork (leaf 0x1ae15c29817) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21c434865) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xae12423843) (leaf 0x87)) (.fork (leaf 0x13e26c4781f) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1822e45a899)) (.fork (leaf 0x1021842f851) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f63dc79873)) (.fork (leaf 0x16a2744a893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ea3544a855)) (.fork (leaf 0x10c16f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbe15c27847)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1722d459835)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x10f18d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1da1b43284d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xee15c1b817)) (.fork (leaf 0x16629c51883) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1822fc5d89f)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1762744d88b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xfa1d432855) (leaf 0x1358ba))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1da2b45288d) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 90 [89, 92, 26] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x16e2d459893)) (.fork (leaf 0xb215c2a819) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d638c6586b)) (.fork (leaf 0x1922a444809) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd214424809) (leaf 0x12620c09803)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1762ac4d83b)) (.fork (leaf 0xd619c31823) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16e27c4b817) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xee1cc33863)) (.fork (leaf 0x1d62bc5588b) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1ba1742a84d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fe3bc678af)) (.fork (leaf 0x16224447889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1c631461883)) (.fork (leaf 0x1ce19c31847) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e63ac718a3)) (.fork (leaf 0xee19c2b837) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1b235c6a8d3)) (leaf 0x15e2ac4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1ae17c2b853) (leaf 0x11a804))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ce33c648c7)) (.fork (leaf 0xd219c32829) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023f460881)) (.fork (leaf 0x1be2844f81f) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1722dc54839)) (.fork (leaf 0xbe15c2781f) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f63d479873)) (.fork (leaf 0x1a62cc49883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3646a895)) (.fork (leaf 0x10416f) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x20230440841)) (.fork (leaf 0x1d22a452889) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e62dc59893)) (.fork (leaf 0xbe16c2981b) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15a2744888d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21b43282d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xea1541a815)) (.fork (leaf 0x1822844e891) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xea1b432825) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13e2744d88b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1b23544c859)) (.fork (leaf 0x1ea1d439865) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622b44682d) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3603c0600b11582a048030)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f63bc7586b)) (.fork (leaf 0x15224444809) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d232462889)) (.fork (leaf 0x1d61bc35863) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd212423809) (leaf 0x640a813024043084)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xe619431843) (leaf 0x12589a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1e634c59873)) (.fork (leaf 0x16e27c4b893) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1be35c63857)) (.fork (leaf 0x1e61cc29833) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x20238440861)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x16e2cc53837)) (.fork (leaf 0xba16c2681d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de3ac678af)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1de1bc35867) (leaf 0x130830))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e2bc548a7) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xde19c31847) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1d639c71863)) (.fork (leaf 0xee1cc33857) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1be35c678c7)) (.fork (leaf 0x1622bc5388f) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1622bc48831)) (.fork (leaf 0x1ae17c2b817) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1f23a473869)) (.fork (leaf 0x20220430841) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x10d1c7)) (.fork (leaf 0x1d21a432849) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x6704e)) (.fork (leaf 0x17e27c4b88f) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1722d44c839)) (.fork (leaf 0xd619c32863) (leaf 0x124818))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1aa2744c895) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021c437831) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xba16c2684b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x17a2e45a835)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23bc738af)) (.fork (leaf 0x19e27c4888f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21bc3584f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xde1a433863) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422744d895) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ea1d432855) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1b21642b849) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f63ac5586b)) (.fork (leaf 0x13623c45883) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xe21b43582d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1322240c809)) (.fork (leaf 0x1822844f89d) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1822f45d89d)) (.fork (leaf 0xe61ac31823) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b22644b889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21d439865) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2b45582d) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc217c2d81f) (leaf 0x122814))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c4768b1)) (.fork (leaf 0x1a224446889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x720dc1a833)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a632c61883)) (.fork (leaf 0x1ce1bc33847) (leaf 0x129822))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x10ea1b)) (.fork (leaf 0x14227c4d897) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1021e43a869) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee3cc738e3)) (leaf 0x3b85f0b015e2a84702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xbe1642b817) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ce31c53867)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ce19c23827) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023f4768dd)) (.fork (leaf 0x1be2844f897) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xbe16c2b81f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1a22c448889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ba35469855)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x131832))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15229c52889) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1e62d459893)) (.fork (leaf 0x1b21642b819) (leaf 0x11e88c))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be3446784f)) (.fork (leaf 0xda1ac3282d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb613425843) (leaf 0xba1340e80d)) (.fork (leaf 0x1822844f891) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x17a2ec5689d)) (.fork (leaf 0xd219431845) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722844c889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23646a859)) (.fork (leaf 0xfa1d439865) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1622b454831)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1de3b47586b)) (.fork (leaf 0x18622c41803) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1a232463889)) (.fork (leaf 0x102169) (leaf 0xf15db256))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x72064)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x17a2ec5983b)) (.fork (leaf 0xce19431823) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63cc69873)) (.fork (leaf 0x1aa2744a815) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xee1cc31833) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1722dc598a7)) (.fork (leaf 0xc21742d84d) (leaf 0x120890))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1de3ac738cf)) (.fork (leaf 0x19e27c4788b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1c234467891)) (.fork (leaf 0xe21bc3382f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x14227c1081f)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xde1a433827) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x2023846f8d9)) (.fork (leaf 0xf21dc39837) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e22c4578a9)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1021fc3783f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ce33c638c3)) (.fork (leaf 0xe21a432829) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x7)) (.fork (leaf 0x1be27c4d88f) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1021842f85d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1aa2644a893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1aa3144a855)) (.fork (leaf 0x10a16f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xea1942a845)) (.fork (leaf 0x1d22e454889) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1722d4598a5)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da3ac5686d)) (.fork (leaf 0x10e18d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xda1942682d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x13e25c0f817)) (.fork (leaf 0x16629451883) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x17a2b44e83d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1762744d893) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf21d42a835) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2b45282d) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 90 [89, 92, 82] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x16e2d4598a3)) (.fork (leaf 0xf21642b855) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f63ac718cb)) (.fork (leaf 0x19226444809) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1d236464889)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb214424809) (leaf 0x11620c05803)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f62ec5983b)) (.fork (leaf 0xd619c31843) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe214426811) (leaf 0xea1cc32863)) (.fork (leaf 0x1762bc5582b) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xba1542681d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de39c6786f)) (.fork (leaf 0x14224447889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ae35469853)) (.fork (leaf 0xde1ac2782f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x620bc1682b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x19631461883)) (.fork (leaf 0x1ce1dc33863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de3ac678cb)) (.fork (leaf 0x15e2ac5388f) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1622bc56891)) (.fork (leaf 0x1ae1642b817) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021f42e83d) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ae33c648c7)) (.fork (leaf 0xd219c32849) (leaf 0x12a824))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023f478881)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1822e45b899)) (.fork (leaf 0xfe17c2b84f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f63d4798b3)) (.fork (leaf 0x16625c49883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235462855)) (.fork (leaf 0x10116f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1622a452889) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e62dc598a3)) (.fork (leaf 0xba16c2981b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13a2344580d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x19e32c4784f)) (.fork (leaf 0xe21b43284d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x13a2540e815)) (.fork (leaf 0x1422744c821) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x17a2d45689d)) (.fork (leaf 0xca18c22825) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13e2744d893) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23646a859)) (.fork (leaf 0xea1cc32835) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1da2c45688d) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1622b448831)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da3ac5586b)) (.fork (leaf 0x13224444809) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b232462889)) (.fork (leaf 0x1d61b43582b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2402803004003004)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1c61ac32863) (leaf 0x12581a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1e638c59873)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ae34c63857)) (.fork (leaf 0x1e61cc31833) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe214426849) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762bc558a3) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x16e2cc53897)) (.fork (leaf 0xfa1742d84d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3bc758af)) (.fork (leaf 0x19e27c4780f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1a233c48851)) (.fork (leaf 0xde1ac3382f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xea1941a825)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xee1bc33863) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1d639c718a3)) (.fork (leaf 0xfe1dc39837) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x17e2c4578a7) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e22c457891)) (.fork (leaf 0x1ae1dc2f857) (leaf 0x11b806))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1f23a4738a9)) (.fork (leaf 0x2022043e879) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1d21e434865) (leaf 0x12b826))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x5b036)) (.fork (leaf 0x1be27c4d81f) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1f22e45a899)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16a2744c895) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021c437851) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xa213c2684b)) (.fork (leaf 0x15e2b45588b) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23bc758cf)) (.fork (leaf 0x15e27c4888f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21bc35867) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xa213425845) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1822fc5789f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17627c4d81b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1be35c6789f)) (.fork (leaf 0xea1942a835) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1622bc568ab)) (.fork (leaf 0x1da2b44682d) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 90 [92, 94, 82] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1762d459893)) (.fork (leaf 0x1b21842c857) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1f63ac6586b)) (.fork (leaf 0x19623445883) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1d633c6584b)) (.fork (leaf 0xe21b43584d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12222408809)) (.fork (leaf 0x14227c4e891) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe61ac31843) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1722644b889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1b235c64859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10e615266))) (.fork (.fork (leaf 0x102151) (leaf 0x2023f44087d)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xc217c2d84f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023c4768d1)) (.fork (leaf 0x16224446889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e635c698c3)) (.fork (leaf 0xde19c2782f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c631c61883)) (.fork (leaf 0xde19c23827) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee39c718c7)) (.fork (leaf 0x106a0b) (leaf 0x1378be))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1de3ac738e3)) (leaf 0x3b85f0b015e2984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1622bc568a9)) (.fork (leaf 0xee1642b847) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x104a07) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x19e324638c3)) (.fork (leaf 0xe21a433865) (leaf 0xeadce252))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2844f88f) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xbe16c2781f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x16625449883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x105603262))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1722d41c835)) (.fork (leaf 0x1722a453889) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1762dc59893)) (.fork (leaf 0xbe1742d81b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15a2444688b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be33c6584f)) (.fork (leaf 0xfa1b43582d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xda1341680d)) (.fork (leaf 0x1822844e899) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1822f45a89d)) (.fork (leaf 0xea1b432863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b22e44c889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235464859)) (.fork (leaf 0xfa1d439835) (leaf 0x110619430))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17a2d44e895)) (.fork (leaf 0x1da2f4588ad) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 45 [46, 47, 13] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1822c456831)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f63b47586b)) (.fork (leaf 0x18624c41803) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d232463889)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2102202402803004)) (.fork (leaf 0x1be27c4781f) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x17e2ec5989b)) (.fork (leaf 0xd619431843) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e638c698b3)) (.fork (leaf 0x16e27c4c897) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1b235c63857)) (.fork (leaf 0x1e61dc39853) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xba16c2a853)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xfa1742d855) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e234467891)) (.fork (leaf 0xfe1bc35867) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xda19416825)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xee1a433827) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17a2844e81d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf21dc2b837) (leaf 0x115623444))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 88 [86, 96, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822c457891)) (.fork (leaf 0xee17c2b847) (leaf 0xb6565234))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1e23a473869)) (.fork (leaf 0x2022043f871) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ce35c678c7)) (.fork (leaf 0xf21a432849) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x5602c)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1021842e859) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1aa2744a893) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021c43786d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xde19c27847)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x17a2d459835)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x10e1ed)) (.fork (leaf 0x13e2444788b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1b42682d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xba16c0e81b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1822fc5b8af)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17627c4d893) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfa1d432835) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1de39c578a7)) (.fork (leaf 0x17a2b44682d) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 43 [47, 35, 59] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 90 [89, 94, 26] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1b21642b855) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d638c5586b)) (.fork (leaf 0x11e23445883) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1d633c658c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x14620c11803)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f62ec5583b)) (.fork (leaf 0xe619c31843) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13225c4a889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023c440871)) (.fork (leaf 0x1d62bc5582b) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xfa1742681d) (leaf 0xce595242))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023c4778b1)) (.fork (leaf 0x1a224447889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1e635469893)) (.fork (leaf 0xfe1bc3384f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x19631c61883)) (.fork (leaf 0x1ce19c31827) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ea3cc6a8d3)) (leaf 0x17e2bc4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1622bc56831)) (.fork (leaf 0xee15c29847) (leaf 0xb4561234))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021fc3b86f) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d21a433865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xca15424845) (leaf 0x5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f22e45b899)) (.fork (leaf 0x1be17c2b84f) (leaf 0x123896))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba35462855)) (.fork (leaf 0x10616f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xba15426845)) (.fork (leaf 0x1722c454889) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e62ec598a3)) (.fork (leaf 0xbe16c2581b) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15a2744680d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de33c4784f)) (.fork (leaf 0xfa1b43284d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c22844e891) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x17a2d44e83d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ea3545a875)) (.fork (leaf 0x17627c4e89b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1c23746a89d)) (.fork (leaf 0xea1cc2a835) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe615429813) (leaf 0x14227c4e89b)) (.fork (leaf 0x1da2c45682d) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1101b1)) (.fork (leaf 0xc21642b855) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1de3ac6586b)) (.fork (leaf 0x19224444809) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b234464889)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1762cc5583b)) (.fork (leaf 0xe619431823) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ae27c4b893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd219c32863)) (.fork (leaf 0x1762bc5588b) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee2dc53897)) (.fork (leaf 0x1ba1742d84d) (leaf 0x121812))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x10d18f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xde19c17827)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xde19c31827) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1e639c718c3)) (.fork (leaf 0xee1cc33837) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1de39c678c7)) (.fork (leaf 0x1de2fc588af) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(bitC h 23 1 1 (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e22c457831)) (.fork (leaf 0x1ae1dc2b847) (leaf 0xb8569236))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1d239c64869)) (.fork (leaf 0x12622c41803) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1111c7)) (.fork (leaf 0x1d21a432829) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x6a054)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xe619c32863) (leaf 0x124898))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63cc71873)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbe16c2784b)) (.fork (leaf 0x15e2b45582b) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e23bc678af)) (.fork (leaf 0x19e2bc4888f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e2344678c9)) (.fork (leaf 0xe21bc3582f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15a29451825) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xee1bc34867) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x10613f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2744d81d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ea1d432835) (leaf 0x114621440))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x17e2ec578ab)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1762d459833)) (.fork (leaf 0xf21642b819) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1d632c5586b)) (.fork (leaf 0x15623c45883) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1121cb)) (.fork (leaf 0xfa1b435865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x15222414809)) (.fork (leaf 0x1c22844f89d) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xda1a432863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1422644a889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf21d439855) (leaf 0x134838))) (.fork (.fork (leaf 0xae15429843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17a2c4568a5) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xbe16c2b84f) (leaf 0x122894))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023c4748d1)) (.fork (leaf 0x16228448889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1de1bc2782f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x7a0ec1a833)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c632c61883)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1298a2))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x110a1f)) (.fork (leaf 0x14227c4b88f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee39c63867)) (.fork (leaf 0x1021e43a859) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1f63cc758e3)) (leaf 0x3b8580af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x298c4a84327893e16ea189c9b306250c96590846d08aa0c861ee83df034d0c4e4db81ae86071dd44f8875685ff2c644018bd70ff90bf62f880a304a10bee5c3886085f317c42d742f787b60f640d342f584b62dc412b42f392ae2c720c5cb1f1332062c4ce42f187920f140d342ef96420d1411f42ed873e0e940d542eb9fc63fca10bc2171c410ba610b8e1e85cf085c70e42e5842e386a171c2171c31074e0e98d3485c3074c69942df83a634c216ec1d31a5d0b060e98d2c83af075c69342bf83ae349215ec1d71a450aee0eb8d208573075c68f41db83b6342215ac1db1a0d0ace0ed8d048563076c68142ab83b63402153c00b19f10a3e1038ca6850f081c6524285840e328a13fc207194109d608c8c8483c7078c63a427383c631ca0ffc1ff18cd08260ff8c6483b3315c10481d9189109c61048c4484d32c443b1424f962a19b2020cb0f008109362378b2084930c4c5914247958a1a84430424595ba090e48b8a04848325e4590848308a508fe2328454847b2c644018bc5100108e61ea81a6846f1dbc400422b963a15a4114c3230721089e40387610fc901de03b81a6843f38cc71a821992320c9458e42179c2a000470b41b5836a2c62100c9f313ea06a202cc36d00b20dd20f0cb170fca2efc3f141df98fa31fc048c6a301222c7a0edccfd037633fa0ebcd1b1a3a04de3bd8b19026d075669b8d3902df05bc58b879f1631074e69481c31a55046e6758ce916c23302076c0ed19a9002e0058ce519aa073c00581dd040e339408d8c97194e32e400582070232339408d8ce7199a333c6608cb5194a085c64a41cf99562d7c656411b99aa32345a98c8e8017086408d82071952077464d82011916078c63d81d503a6075c0ed81df039e002c7f88fef1815002e0058c18839f073c61341df83be30c20edc1db187d075e0eb8c4e83a7074c62f41d583c231b208dc20703ba04640f181ff197a32fc6568ca7192e32646478c8718ea319c10f81d903aa311c6248c43186e046c61a421f98ae1c3c6294219840e077408c8cd119a633041058cb9194e326410bcc8518fa2d2c63f420b998232ac5ac8cac8413082461981b1186908260ea8c36840f32740e08c9e83bb04641008c888233081c10481dd03b2075462c8c5b18a6311c6248c43186e046461a420983fe31a2103c1e318ed080610081ff03c231aa100c1e318f107fe630800318c5078e63781b718e107860e981dd18b9074e0eb81d31899075e0ed81d71879076e0ef81db185d077e0ef81e11fde3fb460441e18016305a0efc1cf184907760e981d91895074e0eb81d31875075e0ed81d71859076e0ed81dd1fda3fac60341dd801630520edc1cf184507660e981d51871074e0eb81d31855075e0eb81d91fd63fa460241d98016304a0ebc1cf184107560e98c2903aa075c7f38fe51801075e0058c0e83ab073c60e41d383a607547f48fe7180507560058c1083a7307c0e7cb131835002e5878c0c801300245de800a839700245dd800a839300245dc800a838f00245db800a838b00245d6800a800f00245c6800a800b00145a080068387001459f80068383001459e80068007001459d80068003000459c80028377000459b8002836f000459a8002836300045998002835f2c545888b2c83572c4c5878b2a83532c4458a8b28834f2c3c5898b2683432c0c005419f9602002a0cecaeb0015066e53d800a833329e400541959266001a0c8c931000d063e4978006831b24b4003418b9256001a0c4c929000d061e4938006830b249400341839246001a0c0c921000d05fe47f800282fb23dc001417b91e6000a0bcc8f1000505de3c9800682cb1e4400341638f1a001a0b0c78b000d057e3c4800682bb1e1c003415b8f0a001a0acc783000d055e3aa800282ab1d4c00141538d8e001a0a8c6c5000d0536361800682971b0400341498d7e001a0a3c6b9000d0516346800282871a2c00141418d0e000a09fc683000d04f633f8006827719e400341398cee001a095c675000d048e3398006823f1904001411b8c72000a08cc6370005045600386350009044e003863300090436003863100090426003862f0009041e003862d00090416003862b0009040e0018629000104060018627000103fe0018625000103f60018623000103e60018621000103de001861f000103c6309800881df184400440eb8c160022072c5fd001103862cd80088197166400440b9892a002205bc335000902d6199800481670cc400240b186520012057c2ff000102b617e800081570bec00040a985f20002050c2f70001025617a8000812705340024083828e001203fc145000901f60a1800480f7050400240798212000203bc107000101d6082800080e7040c000407182020002037c0ff000101b605c800480d702dc0024069816a0012033c0b300090196058800480c702bc00240618156001202fc0a90009017603e800080b701c4002405980de001201fc06d000900f60358004807701a4002403580ce0012018c065000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x17f211ac23116d608d231dcf9114ce3e4a31cce87074e3a222fec1b7079217f231bcdbf1112370231aced913723b6a319c005035518c66fd82d11bf118be6e68dcf1b7e37046d98b891b5518b64e18b3088a72c842298b5708b918ae1ba8b4306e118a62fa809d04a1189e58f832d0c4b2c7c1de846507f5188e06b82a2837b06f458c462195862afc598461f877a116230ec459173a114a025cb1d067a121c025461b94da158c520461994da2c7230bcb230622176c268450b936a26c4598444596460c3428584d4872f0294153c5f504a10a1e12f825884eb1e8c3d481a88417081410181a6840f2c643bc853c83bb2c64532833083b711144dc8b1e83af0e5c58e41d38f721eec0d441198362190a076c7b50f5a06a2005c6170c32074c0eb81e31a32076c1438275001604640ee820719f233a467d8cab041603b46568ceb0dba31fa076cc85193203b46568ceb0dfa323a076cca7192a329465d8ccd01da338213ac275196a0a9c08d8cc8850f0a9c08d8287199a338c0058cfa8c3307546a146179aaa351215ac1d51a81078e15a8617050a338c0f18287199d185e67b828519ba335467a8ceb16c633a2142c1e31996332410581ff83b232c20f1c1d904ea32da0ecc2850c2e18640f181ff0c26076230cc1df1905185e3018c928c27184c628866b18a5184e58e861318a619a462846139632314c02b8c508c23381c0038e088c1f39040028e428c17393c728834916411826789848f1e29162e5918f870aaa3e221f0cb2307c23ecc2c58fb087c30f8459246059fa6072c7ea428f9fb600247ee428784ea32ec147860303ba325a13ac2870c0a077c13a4605992a180e64680a7191d18066748ceb0ea21d2c0d745ff9d023a5474b8e871d1239ec5d18e708bfb022c04045fb8c921bc22f7c1af0bd707040d545e986360d3c18045e38ede1ffa2ecc001068617622e6c95d0b9917765788a511485176618383008ba729245f98a4289ff287c507446f88de119427f86f48a2b3d9c28a8f688b9b258c0d745c78b0a168a2e2c6cd0c92190a2e1c9770d2e1a3a2dfc7010de916d609b80a710e209422d9c5810b5b1b2c36681a88b4f2c7458c8a6d066216b448985a68b5b158c4a845a7866206a22d1c93b083d04fe58c87fd0b3a04fc0d745a1963e167c5fb899e8b3f265c58f459d963214f40ad87fc8b370edc1d681aa8b332c6447287730a79165e2fa85930b2b152404e81aa8b2704b42a645919db23b6c25e89cb163d163e5928aaf17ee2ada11cc3d10471162e2e68b2286cb16d4592404b963a0bb40d5804b06c916265928add13ce2aba2c3c7e1162d16162368b208b031cbc0a385798e7606ba22bcb2101ae121c22b43ab84be098413281ab07520eac597457786ea016459184d909a202dc04181aa8aeb2c8406b8456816302c40d5456d83f205cc16682968a7704cc12843ab8a760eac1ba456583d202022b1c937127206a22b0c50b0a1a06aa0a3c72f028e1caa2acc2ed06dd155e14c82a3171622ea2a9c999163d15462e484a50b75153613082588a93094412b807b0a8f098c0d5454394a62c8c188836c8a7f271c4e681ae8a7b1fe458c45258f8e1f2c37743dd8be20f72291c80d091113867dc85f91f750f867d88fb307c22b1c58f43eb962e1e5c3ba86f307d61ce427a84e08a4326f44dd81ae8a33176c1f94513921a111c288ca1314322cc2287c69d096e2c7a281c9eb13d206a227fc69d163d13f61ca8b1c89f735cc6c442679b7e099c6e044f98f2e0cc227ac73d0e7e1222278c7030e221bda273c77709cd13be4d08b1e89db05040aa81a8829b127c23b414b829a052c37744eb8ba208ca0dfc51b165d06e658c81bf16de06e2273cadf065628245f78a0c89c328345028187035d13767cd81c71f39136e46188d306d2131e5c1829887270b2c1c944bd9db210dc76d44bb9ece3da450f8a21035d12e61e085b4896f2c8422b8ba708a512d63ce8a4689673aac76044b19e42071479144939f7a124a24ccb2107a6114a24bc8c30d9e2bec3d383cb1175125658e857307290f3e1e78fc689270f3c7e2448f93c2123c58e44918f2e1dd419a448995ae2b44598447b962e1fb43f987e688ef17242dc445588aa1cc2233c29b16fe0a5a230c8c30d9e1bca22acbc10e65113e4f38adf0ee22812226caf715ae238c5844449888e281450d8ad71661058658b87e102c21f7a223ca0717fa282a216c7a715f62922215c47f163910a64f086670771109e365868e883f1154590441b8b9e0fb60f585b487d72c5c40387590fcd0fa6404880087cf291c5ff8a4487cb20244068b3087c73d9c2878f6887c33ec42ee8fb287bb07ac2dd43cf9f8207247e143cd8ef228121e5c851109e06a21e2c32b155d0e364be838c87772bd458443b98e562f3c39643b3909a212c0d4439d975211521ccc9e704890e4e0fe8296871f1e74526438d92f606a20dfc1bf16310e2e3fc8bdb0ff50e1e2298b2086f7244c50243798de22f3c377437788ae2c821b4c8d305410d9658e8361172e0e521b0c39916390d760e4860282430484591434b86820cec0d343378ad615b43fc4335837621043ae875686670ab40f8829c86632c643ba87f8865f06ec3ae87a30ead0a860f282a0865b10d421881aa86071e5c18141b983722c62195c9ef13e206a2194cb1d1276) (ReplayFast.packedGroup 6 0x7546a6400f801e00340d88051069600b2040c1b7018e02240fd8080875b0edc4b0896b075a17ba213c97d0d2a06dc42186af084d139e07f80f909cd137657e876485c3181c2c641d983b20b82104c1d919b208243028cf085570764155858b19b50f8626e83e08eaf1d5c1f0476389ba1d8a3e6c7570ec51f267b28f768f8b3d8c7bb47bd9eca3dd23ddcf631ee91ece79e8f528f5f3cf47a847ad9dfe0ba23d4ced71dd91e7e76a8eec8f2f3b5c77547959daa3baa3c9ceab1d851e467568ec08f1f3a0c74c478d9d0a3a623c5ce851d351e2616f8e6c842f379410b47879bce085a3c2cdbd1ba11e0e6dd8dd08f0336f46e9477f9b2236923becd931b4d002e0058d8085c3336415541d985c2076465942e1995e331a147cfcb051d0afe7e4828e856b3f2c7e742719f923f3a062c0c51ad1002e062800b1ad5078e1388d4e818b1df415a82e1057e03140f18d168efb09c46a9477b84e23542147cfcd051d0f3e7df83ce87c33ebc1f047639f5a0f82323cfab0c8d1d7e7d4864689bb3e1426e47579f061372309cf810c251d567bf86128c073dec30147539e8618263a88f3285d33c4417442e79e1e0b9a258cf0d0962182478d44b189623ca23a8c74b0ea23c1c3048f168ea312c4792474b9de21d1676e87439d8e1cde759872d9d421c7e74586319cea183e10f8e5e85bf38c416f42dd9c5e0b7215ece2d0579182e71482ba843f0b8c305860f1c4e087c71b460f8c1e3912305c60b1ca5085e6fb8216856337d4158427f9be609fa308cdef04e50b8e38d82e30c2237b43188dfc8c231844705471b9bae1c666e187139b5a1c3e6cb87099b0e1a3e6b882c19aba0ae60ea8d48855733bc10441d58c0a075416082b91a1e33b415541d583aa34ea302ccd70b1732bc66141df9886077a175cc4103bd0a3e175828f0c0a3f62147c28f1fc10bae175858b0c0a3f5a2c5c28f1fbd137626e8f990b163e3a26ec4dd1f45184e3098f970b163e32309c4dd1f41180e3018f950b163e2a301c4dd1f3d0ba617486091e3d0ba62588f2c85cf0b9c3048f1c85cf12c479542e585ca182478c42e589623c9a16fc2df05ca087c71f42e58c1e393216fc60b1cb50b7616e82df043e38f216fc60f1c950b763058e58857b0af416e821f1c750b763078e48857b182c72b42bb85760af410f8e38857b183c72342bb8c16395210bc217057618c470242bb8c22384a158c2e9056218c470142b18c22384213fc2e704fe18c4700427f8c22383a139c2e504e618c46ff42738c223832138c27105be031468982bc84e3075469f420984120b7415d82b11a2108260ea8d3c83bf09fc30181df04e608241388612895712ac59146719e0a093478143ab84c60eaa180c9370b5a158c0db869712ee16fc34740b180020dd402c80b10601143e28783788b8b09d42b181a90cc6171201bc033006e19c2085c1bb02d204bc085462d9db23b6c2c8862c89ff243427f45e39632201c2f141cb83962bc45834705836e021c04047039642119430f4459891e11622f4c0010bd102f6236846e813f06dc05e809f01011c060e28eaf1d6226044e789e48b8706dc2e146ff836e1b2c2e146fd8362171237dc1b7014602022b2c1b70ac91536094854c8777000418384a1060104c60dd81670262042a004c009077513e627c8b188ddf123c24c46eb836e109a1b4c8c306d11136004844c8c2b293c52c8a46844f089c58b42a1855a0a82181c1bb060512162b78009090a1852364c6f317921be2306c29916ee0a722a2c46b03961514306469f8d3e070444d89c90d911ba6476800914ea277c58445b98b722c92248c9f1092102ee0e080ba8dcf1ff458c45b78b6e2c922d7c5af16491b8e2dc8b24800f001c47746e18ffe2c6236fc80116311b763f38b1687e70fcc58f46c78002240a0e3c1c715051b160e48aee8d87254458e46c18396183222ec45d1641116e22d8b208d7f116459046bd83821b2235dc99f163d1ae64cd8b1e8d6f000418046b5933a2c7a342c0030d091ac60e289e48d47256c58e469992a62c72349c955163913462688b228d1b06ec08543f187e22c7a1fac3f5163d0fde1fb8b1e87f70fec58f449b838a126a1fcc3f9163d1a2e0e187948d1306dc0404687836200b219cc0050671136626c8b22899f133c59144d589aa2c8a269c4d31645135e26b8b22829f070c0a7468383761d5a340c7e5162d19fe3ef8b1687370e6c58e439187222c7233ecab3164919ee55b8b248cf300245844677955e2c92322cab9164916c655a8b2485672ac459242858b622c920ffc1b70d1d073e0048614818b0acc0628cf319d21d0467540c58c8a0a1466a81cf050a335432280c503fe331c657827f0c06077c13982090c2609c46208b451885073e6608cc5039e07fa062ccab018a32b2290c1e5059a0a8a1aaced90a423b6a1a7c34f06aa069a33acb2515be21242c740d181aa03440d3467391821a8437a467188c22c5a336c82b062519666b6880f1add195e1de832d07f9195625481a68ca72c6440382368ca32c6417f859d101606ba325c9c113922cc21cacb1d07220e5418b805b0355184e3098c54850b0a1466e43e187c23eda323c3e11f6919161428cde83bf077c64046038c063242321ca59149118661a28349067a18645204641814a0b64128463f8ff62c6231ec0d903de))) (q (ReplayFast.packedGroup 6 0x17ba171c1df05d622241718ea28d1f077c175868e8b170bac0ef858a9343077c17582c11bb1031e17581df018d022617581df01110aae17581df0555046e17581df0235075617581df03aa36d23bfc00b0efd1df6005877c8f9b18ec3e643e18c760f823b1c63b0ec5184e31d86128eab18ec3aa47b392661eca3d7c9330f5d0b9e33882e685d319c478082e8933f24cc79c499d92663cea369c6d30daa06a24cdc6d30daa08024ccc1330d1914ae295855507cd265e0d38239063e10824c5c8c112f126260b3816b034d260e0b98175034d22761338dcc9133227444c81ae930311fc1c3497991c21ec445d497392ea25dc0d440b3887202cc0d5496d9d0e0eb4744443f963a199c53886c2887310e421f8b2e92cf2bec306486786860d1c0d343f1963e023c2ed83f0827f2c6458e8a6d027e219a30fcb2108d2187a4afc2ad0c190fb659285f107d91fee57d87fa92b7100420182508c3b1874590495999d61d04674495799561b4465641d9963e3ac425e81d892ab17d409a82528d5b029c35685f904ad254e0b682cb053d254658b8649119619fa4a7c2cd01820a724a6c1df05d6022427d80c70cb2356a4a5c3a107462cba1f7c24907de02442a94949963a18e474a48279ada209c58b49438c723a4249fc63b1ec223bc3e487630eaa24f61e7875f092624c249dc0cf055a183249acb21068a24be236839d873a0dda005c2eb1a8a24bc00549339e5e27b479842eb9a16048468641df962e077c32782ea92633f44147492f83c60312496c5690a6d24ae32c8d468093012401786868bc3178450649298352140c3bb832e924f2c94570889e924b1cf439f8b3092471ce4353873492432c7c12486a10aa5247e5e484ee923b2c744f38a6315be243450781910d45246e0c781890d7116060d7865d0b01246639c86a70e61011e01780470d0d242e2b585368dd71ab4375490388fe2c745368692920305b447fc2d308cd23f62aa8b22918f1cf446386f891f72c7453686670d8523e658c8053163215ec09a816b036911d623a89d3163d23de35983b887170e2c58c463f9632201c3b7863e8bc3061c50245bd8bc216f42dd423d9632201c3b6823c91030b2c44048f5900e06ba479c8090dcd23c67b087c910ea23be7b88f7307c63d547ad48eb868e0d0c45348e9920a1b1a0e8cd6d03a235ba360cd771af2175632c8d5b0c6108262a785d50d81076675c8ecd1dc5046e0ec811b0411239e1a383431149236674888d79cca39ea411cd6d104635ba467c761048f232c12348cd9db2110c76d48c590f6161a45ecb190ede28340b286de91733d247ad489b91362c6245bc271057d224658c82070ef2224245acd951b3922b62e585ba915709d43ac453f9db214fc76d4507858e0b5c283434d86a60d340d348a783f207ec0d348a583da07bc0d348a18eba06a20aec15d02ee111a40acd6d102a35ba283c5090a0d1d663ac8682913f16c45ff867c91371de45328207112304ac36f4693963a123c3338692911b06bc189890b135d222e7688ee6827f04240828139027d222671182491c49221e169888182da0a5a43ec0cb165d21ee5278a51166121e67a688779ebe3dc20edc1db035521d63e68755079e1d7c1388493057d141e2838b2e90e722140d74871910a1af2437c2d5165d219e58e865f14da0bca395c9db0e55219600081a88e571acc333872a90c72c8406784690d7d217639a8bcd0e5d216e39c86a90e61216635781fe90af157429b48558d42232c37848478f3a2c5a154c2a905860a72416c8c31059177e2ef8b22908b17d409a8640907f25a44b28b3088df11b439c846e8193032406681a6907709545b68256905f22fc416c799117520a658f830f08620fea412c17302ea08e220dcb250be2106a2dfc6970b7e1baa410c26102521f8a40fc64d0d91207605380a50e55206658c8a5f101a1b9a401c2cb054520063618693030604fa0a9c7a50f4206a2003c15102a6001a3ffc4a30942069a3fec2d1014e1caa2b2c3d5019215923fdc7b114da29021b7c36f17220dca3fcc263013a09523fbc69d0e721bd23fac8bf0fe71e9c45d47ed8be217e433b47e9855a033c0f282a28fcb2c7c591831109a2136404186268fc709645aa825a8cab129c32a42c985920b6c59747e1863e1ada0a6c14d1649106e20d8b248fbf2c942e581f505091f7618486b68fb704bc34647d9811e0fca3ebc4af0b960f722b2c0a3010e15923e9c35706b2069a0bfc17d02fe28123e7cee71dd212f47668eaf1d711d967a28f5c8ea73d147ab42e59e6a3c2417247519dbe3bca3a5ceb51d9d1d1675a8ec88e873a347514737843e39da396ce611ced182e7308e7c84e709cc30546118c22182a38fcdc51bb11c6e6e28dde8e3307546d747139b3236ba387cd991b69031e0638d88805b00b46b247099a963592347c02d1abd18c66a58d5e8c1f18243a98f588c13182430787511e6d18263048f468c1f181c172874b1e15181e30287451de918162f787431dc117be2c687371d9516362c6872d1d6d1636171871f1d490b8e15d86311d1d0aee10f860f1cf1087e10f827305760b8c715421f843e398a139c58b04e61c6c6f8458b85821c646ed42c185721c4c6e342b983aa1c3c6d841d583aa1c246cd41d5818e1a3c6c540c781120b046ba4089805a0ae46b0402d8556) (q (ReplayFast.packedGroup 6 0x4ac4808b1910d21274591412b9ef204ac24e8b2282573de429a884903e62afc14c88d3106e119c16884ab06be2ad402e8ab70d8e015c5908ab3162e03f45f4884b0a6621a459184a90256193c3438238825704ac5028a0f089e21ac0c685790e621b2424784b7163d04ae02b8f79144628c453185870cfe05840958121049e09a426e866e957f3de41af8b21015e206c2548b229573207c0d74ab786be2c845d48a958432015c02e8f790a6614b4489839090d31de45328a0480bb017458b442b8ee221a4215405d9ef20d7c1d981b1152a017432a8b22956b0f5c5904a959ef20ecc0d8884d109614cc59184a915292a7607e8a9c9473158c3cd435f9ef22c841af80d901b61954591491d88d62cba215c5790e690d7e7bc8b210a662ad47bc853310962134590842b109214d40f98299162e234c559835f0a520e1c20f848f08fe11d458e8b23093a24744898a63089e1b0c32e81af156e03f44b9869d077e28e41bc4ab788ca2c7a55acb17076606c4426884b0b8a2c7423f83868857158c2154ab3855a033c14c435f96423de41af80d901b6195459143b588ca11721afcab316423de4299838708fe120423c884d10962c742b18f790a660e1c247841f0a6a21240f9829907662fa429484ab1226298c35183b514ba0d7c591849d0ba2113c50783ad0a3604742674ab3836203f4590884d10963de42998b170b8a2c7423f838701b219545914ab1963223941034aaf819e24d237bc69d0e721bda47bc9db11ed2a7e06b8900953b09d437e43f9963e0fe45a683fa952f0a645ad829e952b2c8411c838708fe171458e442b88560e1a3c2cb250b9616da3c0c7850f0236fc6e08db71b562e222dcca530b9216e20a4c6f302921bc2548c2ad03e20a8a535cb1914e213e252dcb2505662fa432249bd8dae1b641004131822e04c23d9ccd512ae046a3d7cb2107a226023d6c7ad0f650ba617487b2857b0ba43d7427f84fe0af24cec0c51af91ece4ce87b2933f26747a7460789623b7c77c42df85ca22240ef82eb0c0d0b7616e888905be39ba4c5c2dd1cd5247e16e8e68896312c44cf42e79dfa0b9a40dc0d914b51f9e32787e6902f12f458f853f1036205c316457f94ca15fc58c48d391a62c5a1dfc10313e6158c12486c6869f0d3c0d38655077d246e367898a8fb30ab4067816d100501ce58f85db0fb10026535800880df01cc037469388fe1a4a419c5410aaa2c5c3d385d288ef279c59289ed08ee2c8a37dc103106514ee330853a894325842cd896b124111c628f89bc83f707ec06c83d50df506260c48b1f031e247c48d420988e2082218fc4a107a20c7c2ec4a8f90721d743d086828d831c243604827904e35ba384c77b0e112a2600f801906592a0e56e86449503035c35f4a7f8a9e152c5974a7d907a0aca2aec55d0ade297253dc0db083d237646e8849105929e632681ae94ef036c4534a759df60b9a539c6670a7929a64f689e70509299e0b58a5f80a61a1a52ec2af054a2cba493cb2512de2b1441b892694b7036c0d34a578c9e0db252ac5e1035d09164f38a630489227e44f8b24921f273c358489b921e226c0d747678ece1d62529c4ad095e069a494c0d90d1120ce07f80f9106624a2334c7ad0f5d08c672e8e6480c30ec45168b2e80af015c3348b1880bf017c0308230948b3b8c521c99f1dee12c251fc0210032151c04c883a9473193c1b8406980ce01b4118406380c601a41184a378dea2efc37b48f5901623d2519c8df117519b66b68d6f104619b2516ce87076a3a221d8ce8907623a1a515ce8717463a223a8c75105c928667ad8a159e823d222dbcb25050a2eac2db4a13963a245c194424394c6090a116c0ed148102d605a81aa80cb08b40328232942336cc6e44a0781b21f4a43cc99d10f117fe2ff8948801323b4004454784c2151a500c3c70b9e16ea4ffc0cf12bd1db658c88070eda1b7a2a8c3c10be215420ebcb1d03ae2e5427e43bf86360efc3ee49fd859a09942f380a504ad034e06986868f3719943cd89fb8c92046229dc79b0df914562fa853a837f3d9c7b48515037d27e66df88991b8126f628e81ab143e26f24fbc99d1e9927be34e81ae93cb04dc34649e3861e06aa4f0c12f04a1274e5078bd71411272e001843d0355156619f8558937b000c0d749bb96460c442bb49b9922a1b1a4dac259169e09524d8ca71048901be037810a935b39c47498e5d0e5926a656f867691e72c6446d88f28a7314e442b49a7814a10822bcc7390af12696188854106d91cbe3978bcb0e6501fe116807f046120be0878127824e1a32335c8e1105d015e02b866b1639268e36886f492672c8c2a08616878b2c9456f83c487e32c7c04783f10bb62e941f94921838606ba478cb1f158a248243acb1f123e1ae231dcb230c7623c23abc63b10e919c631d87568c1f19c449981df11120bac30747ad8ce21eb2172c9330ce20b92301c63b0c05182617589330ce2077c44486091eb912c633884b08ef70bac3bd46119112184210fc2eb1112077c10f8e7c857b222415e42c185d6077c1608dde85bb222416e478991121e220f1c2eb03c500b60ef82eb0059031617580c48b1b077c44482eb0b1a3b2215dc2eb1112077c15d427383be222417582728e6f077c17588890e6d1c6617581df0e310ae617581df057117be0ef888905d6) (ReplayFast.packedGroup 6 0x13645b584d488a728bc0a2c1370fc505062a38234805b29942f08157168a2c7c58d8973005a14ec58b402d964229942f08157168a2c7c58d89730f6a2a8430c81b1155a3e944b78ec5156a05143bc81371d5e050477789d31d122ce476d81f3031a3eec2b18b1d1ce63974155845d08a60e1c231846b049a33042cf86a11262255c4018dab0ef603146c18d8f0efa099c3c18d951b4236dc6e687870f121e3c25987950c322994089810909763d5406b80d9052a0a4466a87e312b200b43378d8d1676378c158891f1cfe3a547548ebd1da23b9c53a82e90f762a545148f7908b61d5a498c95716723b6c40189d31d1229942f087791b561dec0628d831b1e1df413387831b2a36846db8dcd0f0e1e243c784b30f2a3eec089810909763d546ea80d71bc233541588959123e00b473f866f1d2a36347548b3b1d7a3774768827f1dce399453a8e7b05d23a443dd8ea71d723b347718a43133e3d7c7b88763079e24c4249875f0c263db47ad8f411e912a565918a490caa2bdc54a88570ade28ba22dcf711ebe3d044fb42ab92ae1ecc22d8cc10555116e590846d08b52c6e5a28b39031a21d23f7c37d06e91fae2f88b1a8d731fac3f785e0828b11fc59b86671639050659c818d028a05045a286b8968f063459c86b9168b14cc58e8a71121a2c8423283bd13a614cc58e866705e62cdc1a4845c88370ef420d4b4393ee3d7a5a0c09306d92cfe38f86108127193c58b408181460f0c040407d80fa024c3f14b3d86220dd24e9c1830322274a135cdbf04d6370259dcd9504ce36745084b39830a06544e94b37891e11fc58e8a71121a2cd64e981910d310fc623983f081872c8424380c306ed116e59084870186116a085c11702152cce4ab8cd512b2022212dc54704b52cb64ab82aa9593367c6d98ac8831b06040c689d2897317c425c4a31814a28c2595c91f1cfd2ca606186be964f028c2104b1b894a0f4c4564b1597660d92155c95905552c4e35989ae962305b41154b0f8d2e06a2586c2d11152119a4f1c8d311462a5a3dcc7b90d0500ee5058bf1141900c601d803106e10fc658f831107e11116591830d088a2dac26c491d88c62472490c43d138e24824d3c5f5134d0ce64f1832d0356158419c4b0b9d0e166c7444b05814a2c12584c27f1b923772250ce8709423a22583c07504a12c162108ba508452c0e47481ae93e727cc4898afe80cf0fcc03383fa96032c7c3508552896321b425882eb1112077c3028ef884ff21b413f42df90da0b7a308c86d0c210ac643682b08f0f21b43c3421790da085a15dc86d05751cde436873685c721b41714aff95be21a22a9cb1f158a154a0fcc51503f1248649081aa95fb1ec447086e691332bf444c88830fc52bf60d78899110a1f8a525c9e714c6292a57bc6550a8214da579c0dd083d18ee4cf863b1e823d22577cb21078e11942d14aed85960a5a575c0d5009e1a1a395c0d70da21caa116ca6d045917de2f685f70cf51f4e11c81a70fa61f82574c465077a117a573cadf0eee178243ccb25158a25bc33e47919cca3a042ff878b1d521e4475e87951da219a477387bb14ea21e43ab45ff9d0217fa56dc6cf118222ea134c10301fe2c64333826895ab2c8c08e850d09ad22d66e6862f0c6e22d2569c5cb0bda0f4c0f885ba905735b44158d6e959f2c6433388e10b3925ae743896b1d112b261338dc88e5723943954ac79ede3d043a94ac39ece3da451086d8957f04842684ab78cbe202c3734a9f800a06ba335c83d0cd52a562a08b2280f70b3412b807b04a1020e04184d894f319845584a31859a0942517c26504be2cba511c13704a926d6130812d136928264208843035126763bb8682924715fc2938a4892032ad433b474d8bbe172433d45558aaa2c8a37bc6f7177e1fda3a3c7470e9a12ea436cdeb11a637a2062c99d018a21ac6b140c5818a35ea435cd6d1ade356c5bd8d5890073a7c55a8e9c8db33d9c2388f688aff15fc5318b1c8daf04f40d740698dae1b640d440638d2e07fa02fc1ab0a8e0234031806900be02ea3f9ca4b17ba2902398c46506220162337cd770cb22c5a299cb21077a11fc1af44c796320b4433386e68537131c14d44ab849a1ad21afcb21067a0ed2134cb1901da14f2127cb190cce2ac2115c1e5100505fe57d88df0d9e1fca057c6cf117501767bc8be900ba02bc5178b23093a05fc43641639dde2c841bb84b708c62c7c75781bf0e961eec7748a7513ee3d7c7b88763079e22dc249875f0c263db47ad8f49148604ae7718ee50c6a3b143a240f594da0e3a057c8491ef214d405786d108ce0b2c1af8b21175221247bc8535015e1b4458b846705a22fa429984ab16321de42158057152a199c1158868815f3de4299816304320174489852d06be04ac29a80af121203d42548b2281eb2c74424826908ce0b4458b866f07221cc407a8053049e10aa398c239164119be5d48b2089bb299447a879d100910ae58c8a65071509a640d8b2082c7058c590424f90d610aa0b1c35f156a3de4255805d0d8e04ac4248be902c63de424e8b2282c7093c1348771089e28245118a3102ca058c0f042699ef212ac4348b19153e07cc05782691ef214d45598579164612a440d846705320b4446989230d9229e458b4269877a2c7a127c905077a2c7a095c84917d23de42558ab7157e)))) (q (q (ReplayFast.packedGroup 6 0x2b5c5688b170f4e2bec2b98b1d0ae2157c4f3857f10a2213c2b18a4d149e294449280df0d92192452b864f079611ac1b88463122628bc1658b7904ae208404e859a8b0322ec15982cb0fd223542df8ac10e6e04842298a4f10f624944ec86c91716193c4c6858106e109960bf8b170afe2eb429885270a5e2c644f3852d121615cc58e8afb0ae2157c3f5867710a2213c1658791026e28144898bba84bf2ef403740b784ca097c05b406f89fe01bc5108a0d026e1dc43c882ca977b14c45d685270a5a0964591852f1216279c2bf8044957328843b88a0c80df15e455c4045972a220415282af01b62b7c16585710abe1e4409b806f103608e435b80450432146c505417f909205fa5ddc3cb175706c42e247918fc609945d5415b82b628322c0c83f0d61114e58b87a7149a19fc2b18a570f72118c235845281bf24d423680df06d911c62b98b1d0a4e14b42978531121615c42af8bad13ce2c5c2bf8add16420e6448b8137141e2c8c12c851b08e2221c57d82d317561e4433a44718a4e14b42978531121615fc4f38add0ae62c7448b8a0f142e13fc591839902be04dc590896f13b615e455c844d0b022ee416888df11aa2b043f1850b04c626bc354847097571f8c12f80b7923a02da55ccab317562ae25dccafb0c8a1faa5dbcafb11b92e965598b209743212c22dc7730d05112e3dd84b31741056658b879d0a4e14bc298857f0ad22c7458b8807159e199c26384670dc2112c0ac8ba484b3116c59140b996322c5c403879d0afe199c56784c70dc20a7c09b82a5055e096413280b88ca3194c58c81af0cb619423afcf730ebd2ece07885270a5e157c16280b8975f24344b086988f23035c3c84a3981ee28e2443c0d7110d0be61e982f88dbb2c5c40387610db92eb659281f10a5a1e145914bab93fe1bda5d3c5790d9100ee3b78a2100752e9652b86dc97472c5c405864d0b0d2e863ca8668827704ec37a447d88fa118c1bb48d99ce62c7472e863911b12e7e23a841e973b11d41bb4b9b8c261ff25ccc6110f2a21b433487ba972f036c4524b9583ca254a45bc3e10c8e22da5c9c8cd035610f676c843d1db5250e7398b1d1cce39ec4a1467993ba19e2436ce711cce17fc73d8b6f135a3af443649cb9db23b6c46689cb0a7d1bae34b86ea84671a3411d8232830f061c5bc49198da2033c4518b8a8e6b044c08685790e6a2f0c48c42799b7e09e46e040ed922603b2436ced116ea3b9c75c886c968324745a04b8f8af21bd209ecae50485048e091813d0dcd053e0e081ae825b04b40a7487d81ca21f448e847906ed18ee23a863a971b0ef41774b8b8d92024c5a9cb530de9260655a8980971327645984b87906e2b7c44f4b85847217a25c0c0db01b214b43e94b7f88ca062a3f7c7ef08b92dee3bc8a0c808b157c2b88b68805f00bc02249579ebe255a50eca17143a2cc25afcb5f03512de658e82f317861a8a41ac8350dd52b1e4b081ae8b1b16347728a431e9223bc3fe861311121d440ef8a95897a3aba4abcf4b111223bc3afc6130ec61d7c45bc3cf092622da444cf551eb62b1a436cecd14ea3b8c4fb8a431ebe3d247b88f5b10b71d8c7b683cf0c2622dc401c75f092502e659080b9123a0dd205ccb2101c2247459780b908b900c601886868f23216c59047378bbe134231dcb21090615d2302c2fb0289138654a8957198233544ac87368963200c270879085d7138431d416389c2058a172c803152a255c25842df9006255c54a82de83bf200c4ab8a9510da0b9444481df05d61814779493f89c224fa4a6ca9512ae25323abc4e10ead183e54a8957100621b4307460990062a544ab886d0c111d0e4018742843f2a544ab886d043d0b064ab8a9505811e4e40187928967200c259458d9006255c54a886d0b1909ce54a895704e51c664ab8a950e310ae64ab8a95057117be4018a9512ae21b42f742e392ae200c54a82e28d1f255c347458b92ae2a542c549a192ae2a544d040c792ae2a54063408992ae022208dc957023513ee54a84fa83ab2a544ab81d48eff2a543bf400b952a002c6c88da6879f13841e7449389c2124a5bac8031d4d2dce54a8d8e96e32a546c64b6f90063aa25b4cb21123a2cbc23c845c812f025c042892896cf177c2e582b2816f0dd402c80b70a8d2d962b38561123a01625b1cafb109e21442b181d314992d86383870b0d852d7e281877714092d7658e89db0cc61b0a5adc917141d011602286868dc72c943718b8505092d6620f8b5d08b92d5e24380d7070d21ce441887296ab1a8446086cf0af21be4339809316a711d41b64b5193b623ea5a7c1250d1924f6068838690b7120c24c45818d9e276c42d858090fb135443e80e589a2039426a42bb952a200c4ab82bb0e862c5417147fd89c21d8c49e4593825a09842c987fd04a92d360678b20828f199c0a3880096972a544ab8d45018d2d1658c866714da1b9a59bc71b04fd2c6e4f38674816b213c4fa890080d701ac02d80b48917122c0e74b159ce228ac739477d952a363c3be462f9b7218ba13ecb2515f6279c33d427984fa09e40d54aa183e21e12450c64911412a566c181f31b0922766d58db7113924c659285c9078e0a123dacb21019e11b420f466f964a0f4c2f884d88b5f3a1c1d38e888b3f00b45928b2103e617c41e98b2309b32c9458a85ae88b7) (q (ReplayFast.packedGroup 6 0x279c2b78857162e1e742bf8b6709a20964090867f168227f428d8adf16f509a629880df00de035c12f85730a622c5c2bf80d7161a072c5d6425f8fee0ab429041cb8f3a19442298183859a119a0aac0d70a5e14c44fe852108fa157206fc1e5175a072c4bb8ab508e22c840378b170f3a149c2978155030605545d681cb17ee25dc55a806f08e2199c5908b170f3a14b4293852f0afe28d451d8a290ac625e45d180df0ece1bdc0d7825f037614b429785310afe15ac2ad85670fc217dc2cc881b0aae119c1c382af05a2123c23c8a2f04d2207451141838f3625cc100876703060c0c06f87f686072c5c0d78aaf0b01060e0dd852d0a4e15fc12f852d0a5e15a43f0881b070e123c481818311f5097e4868775088e287c12c4155975a072c4ba897700de11c43338b21162e1e7429685270a5e14c42bf8a99154e065c55986f706062c5c2988bad08e22c840e5897712ea065c55986f70afe01bc3ce8aa71532199c2968a291272158c1d981bb02aa055c0d681e10a7a23d458686b901b2097a181c79b12e60ecc0ab81ad16460964370853d09be1ae447a425f81b61f4a0e5c1e5162e14c45d684711642072c57d8ab30dee01bc3ce8a27174628ec3cd8bff0cce14b4293852f0afe097c296852709ca096212fc25909da178c0d7890d09fe287c4748447150a1dd4587825e85c706bc48388e883972eb44f385270a5a2c5c2bf830300de0e3c12c8a51149e14c45d684711642072c4bc8ab30b021bdc1f586670f3a0b8c38d84ed962e14c42388b2115661bdc03786670afe06b45de88e50ef213fc26e430388e224e449b8a29146a2c5c2988bad164201bc0e5897915661bdc3ce852d0a4e14bc2bf8b2316ce0b8c12c84d102420c0c33f81e10352193c40688f50d2e2d4c27f825f158213d2171c4e504b1072e59085270a5e037c58b85810dee0fac03784710cce2eb4590879d0a5a149c2bf89e709da1ba458b8bad00de1e7423886670dee16042768f550976279c6a281e3018a1df45b987b30d822dc46d1878119aa2564660894d1b3e18bc3c38e5d0f120fac7388eef1642196429685270afe28a449b893916462d8c1d98a091baa36ac6ca8b3b1bc2377413387eb0e260ac413f8fa50e3e247c73286111cfe17fc73d872d0f162dbc749879316ea3afc0d68d5911e6178c17181af0a7e3aec3cb8ed31dce29d417487bb1e8209644fb84ff1ebe2b745688ad7150e3b140e58ecd03661632374c79b071e293c52882590db206b438d44e38f3a15fc333856b11e614b4293852f071e293c5288b2304b22b4c26f8be911ca296c3748801157a2e2226fc4e30a12137c2b3855b0f221fe41618b648e3723cc2f181af121a13fc5bc895d09111b664f983b283673a1c41f8e88835b01bc29685270a5e157c2b881b3035a1e4412c44ed8a5a149c272825887d72eb4238806f0cce2c8458b879d0a5a149c29785310afe15cc496838313ce178c06f83710dee160432781af0de20fac51484ed164619fc5b38abe87d71bc434b890d162e16044f3879b071e23a40d48a4f14a20faa276ca29126e24e4276867e88e30794590857f162e2eb4037879d163a15cc298852d0a5e149c49689e708e22acc37b84970b022c8c3f58fa51dde12ec6a281e3018a1df45b987b30d822dc46d187810cb2356431884fb1b3e18bc3c38dd51bc20ac416e8dab1592099c4ac8cd519821c6438d827f131639cc73f878b0e3e184473385ff16de1e4c4a18b751d7e3d5472e86390a661cb47a08eaf0e863ae43a58ed31dd204ac3d48a75057a290c4fb87bb1e923d7c7ad88ef10b51606326873b0d91125e56f88e50ef21784328425f84be1bc2238c06f175a2abc58b8d450f661b045b88afb11ba36ac4bc883d1676196458e85731ab218c427d8d950e26099c38d827f1ce6078c0628b731b46367c3178de30562262c73f894916de23645ba8ebf0c7239743be87810f0e0b743c587930a6214b42978527125a15fc3ce88e10ca63d544ac8cd519821bdc2c586510c220424396853f09761d0c3cb8ebb1da63b9c5918eef0a661fac53a8eaf1f4a0ba43a587bb1dc6290c4cf8f5f1ee21ff43098a191ed9114e47089e70a76125c132c90911d1097e5bf8a5680df2c840f2852f175a097c03780d7048101be5d68b170a4e14b458c8259164615cc58e852f0a62242c2b8855f13ce15fc0378bad04be25dc58b897516322c8c2388ec50ae62c74293852d0a5e14c44858f550ae2157c4f38d5b15f6037c37b80b7032e1fac2c7406f80de149c296852f0a62242c4f3857f0089065e4278bba816f15fc58b897712ea09d457d8e5d1a8a078c062877d16e61ecc3608b711b461e0466a895919822d2c6cf862f0f0e1e2477782591ce22a6454d8adf11763e946d582d104ce17e405b8ac910421e4412b8de3026e065c04e82b11ada247c38c8e7f0e361e2c13f8e650bfe2dbc3c98265149e294427a86c90c921f543dc897284cb096458b8b1d0f2204dc1338dab12b233547a08b231a8a2934229856302421d743ac86171b2a272c36c8eaf0b162e6212fc5270a5a2c6412c8573163a14bc298890b0ae2157c5d689e7162e15fc12f8bad0a4e14b412c8b23162e099458b87a7175a2bec58c8573163a2c8c293852d0a5e14c42b8855f13ce15fc56f8ad115ae1fac2c08b190a4e14bc5d68adf0bf2) (ReplayFast.packedGroup 6 0x1160f28bad016e2c840ad857f0a5e149c591852d0176011412c40bb962e2eb405b802d1642056c2bf852f0a4e0594557847514ae1b24591873d0e8215c458e837501c201644e889cf0a5a05f44a982cb01760abc57a8a2707561f8c09b8513147a058205dc05906ea254c3f582a5055e19141d585df0e6e15dc10d80ba832f20842ca416182c215e20bec25909fe2ae42bc40bb813a10e405d415b82ca2c7405b802d164214bc2938b1708ea295c4e889cf17922eb4298857f16321e740f28667156623cc2f186c902fa056c2bc8abd168d05f60378ad713be00220b2c02d1642149c297847506ea2c5c52b89d1139e2f245d6852d0a6215fc2b987ef06fa2c6455a8b9d03ca033c06d86c90e7a2c8c11c813f022e04dc39b815b168e28342bc8a2104b1056e58b879d15a22b5c03740b7975a279c58b88c3175a2bec05b85690ad62c7458c815b12ee25d40cb897882b72eb457d8b17016e15ac58c81e50ad22c74461802d164214bc293847514ae2abc364873912f2138c4288937032d02de58b88c3175a2bec01685270a5e11d41ba80e11642295c2968f55035a15c42b98b1d039607940ad8ab512ee25d44b787b5032e3b143648b2312f21ce46ad80b70fd6163a0adcb17175a230c0f281ad0f4e00b4590852f0a4e11d402c8a57139e2abc364873d164605f40ad8adf15ae21ec16585f902c220840ee857882b72c5c5d688c3005a2c842bf852f0a4e06b42b98aaf08ea295c3648b2303ca2c743d3836d0a5a2ee412c873709fe04843f3857902ca056a0eec0050b29072e016852f0c7506b658b88c30f4e2eb457d802d164214bc293847514ae15fc58c81ad16322c5c46187a7175a2bec0168b210a4e14bc23a837514ae27445e4852d0afe1fbc1be8ab5173a25e447089190ca615e42298a290b0e19fc406812109ea1cdc5a341ad963a2b3c4bc8851109e065c2b1897508a62abc5d34155813206aa08fcad10c8901be58b83e5118900b659081e5175a00b44ba8977162e01bc46188d30a620a7c14c82d101b6055455a852d0a6215fc2b985e91632206c0dd89731646198408f4155963a17145ca8154830714b4297857f01b6206c3e986b70bd2086458e814301f217120aacb190cce29aa0a1cadf16bd047e09f8137071500b65d689e703ca2c5c08f8b190f3a00b403788c31baa232c6ca88d1177e234c5d6852d0a6215fc14f8a9705322acc16880d901b61bdc4ac81430cce2d1440c838b11ea04dc591813f0fa6206c11c80010bd2077448685c50d2e170c51b84f109ea2cd20a1cd4503c603145b98da11ab2358c58b8b190cb235dc5b88d9d0c5e37841588cd51982075415c8dcb1bba09fc4c580db0efa1e0410b82dd0f3a14b4293852f0a6215fc58e8e73125a39fc24b878b1292194c3288dab16de04242d7826709c209cc3c9853f09762c8c3a189430fd62dd475f8ebb0f2e3b4c77381430e6e045c0aa41439f4a3d5444f8add1d8a3bbc7668a750a663b8c1748eaf14861eec3a2899f0ea2255a08fcb1700de230c4698b94805b2c5c03788c311a62eb429685310afe07cc14f829915660b4406c80db0dee047c4bb897517ee2a645538275059600b42b487d3035a2c7208fcbad13ce060c58b8bad00de230c0f9853113c6234c14f829901b62acc37b82cb16321e7416888d10a5e15fc0a18a35162e01bc46181f30a62234c14f829901b6232c55980d90a5a047c5914143963a199c5a28819126e0e2c47a81570b8a1a5c0a18a37077210a44ef8925138a2af435a83bd0769060e58b8bad00de230c0f9853111a60a7c14c8ab30dee0b2c58c879d05a214b42bf8183162e01bc46181f30a62234c14f829901b6232c55980d90a5a047c5914183963a199c5a2838b0f8e23d409b8a4d15162a4c59181830b3d06b60dd85c4805b2c640168650830704fc5c0411f823e024411a823b027e055208fc57f162e2eb403788c303e614c4469829f0dee0b2c58c879d05a214b42978527125a19444688a370e7e047c5438737031a2ce408b834f0d75047e298852d0a5e149c4968b190f3a07cc2bf802d03162b4456b834f07ca045c08f4155970a206a09fc1170d19047e4f286de81bf0b3406b8296813719244b9406f83ca2eb44f3806f162e037c5d68b21013614bc06b82410a5a149c298811f176e119c166411f81ae0294166852108ce2bec3f68b2304ae2d9c10684d081372eb44f380df1642035c298825f0a62037c5d6811f1642035c586852f048201bc58b81550f361e7409f8be910921b641d98887152e2acc11e809b144e2e8c171413f975a047c59080df02aa14bc06b824104d214c4586806f162e1e6c3ce857f059a119c1e581ad1226194c09f8b0281370abc15285670ab62eb429780d7048214b42938b2304b22b4c284864516822d9439b86c901361d0421c820d043602ea0becad1157a2ee20aac5310afe28d4514893716c6035c0c1411f83ca2c740e58bad0a5e037c08f824101ae2c8208fcb1d06062c845d685310a5a14bc2938b1d125a279c2b980df162e01bc3ce857f01ae05545868aff040e05f408f83b2860709a459041cb96420c0c03780df0a62035c12f8bad0a5e035c12085310ae62c5c2bf82cd03962384233430396422c5c037879d14762eb429880df01ae155c1528b230a5e035c1208a29147614c42968527125a))) (q (q (ReplayFast.packedGroup 6 0x268430847e18be2095a26fc4df1ecd1f4e50b8f688f8f372459b46d98db22b221d4c3a90a8d0b061e3823e84ff0b0413f462383fa0b3431147b394a60a12021cb1d122e010a3d4cebb0c8e1d2a3cdced30c8e3ae23c8c5f1032d1e1635486bc835b1eec0d6477d89f61c3a3b8c33d08ad1c7e38c82670e3d1d9e330853c8ebf2bc456086448eb7282443c47579eda1d0e3aa8603116d1c6e58e85630e351cde572891513d221a239ac6af08a91c6e58e891716a11bb67498b748dd30f4c1f546e59cca162a36cc6b91b91191e2998eae8a27144c590449387c2180c1e78647056a124c14746c1964a2bec07044d9964a0f4c26c46b98c6e36aa2f4c5e90c2117ae7b38f690976147c28e85ea830f24340c38a0e8cff219440d40f1921a03c2335cb2503fa136232fca43133e24fc7a08f488cbb120c594415b88fe0cf40ad43eb87d62c8231dce8712ca3a222fbca53126117a6223871e8b83294c2ec45a79cba2c747398639021d167e7438e8912d62b1a2ccc913087d164e0d7865d0e5d04ee09d86f08b1b2dd451589ac8b1739ec29045099646174428484d28883099c6e4443b9db23b6c21d8441165d161e5508b24830f06440c345839bc20ac22b4cb210906035c11c861c8aaf239c0b24443811a195a1a7c443069d14c66bb8b708a5f219c3f043db87b62c9a293c09d04b914867488b748a2f2c9456288430565144e19e892e89e32c9456f83b30b1d0ea61d48a2e89df18c427d44ed811e195a1a4c3491641138e75c8ecc84a72df412944e183ce04bc32044df83063da224bc48301a21872238c4fb1b3d117e04e883a88a70864502444789f61c4a21cc47f049e2c7220bced91db623341a743eb8906035c30e43b596362c921d5c6a70e690e76301838f8c8e124a1c1c21902850e062f8823a86fb1cb42508742869f27344904337877a1172181ce9116ea3ae2171c94316e90b862448aba80d70d84035842285332c7418b839f06c109ce7a48ecd148909be6ee827e84d313ec6cf8db284bf330466a89590e31096659284f5124a2af4322424b86361ada11ec8d916e908ee52988ac83bf162c30841cb917a29520d6c8770ead060e28e851f0355060606b88fe82fb2c94529878482cb0e745904161956e2c62095c65f0dcd046675d8ecd02562a54771406980d206a4331811880671d6c3b587b8801f00cc007415b87a611b4067845e82b32b345658b30821f1cb43a14109830a060427740f192c22de2070cb25158a29f2065c377096e12aa05bc0cf1641010e2b18b5c806336fc1378dc0805b00b4367802d0da214c40188b250a5a119c0f88299055e16dc2e082d100622c9401686d1162e14bc36586cd164212641e9848f08fe2ecc58e8b190cce1e742d340318062149c29684e504b100c60f28031005a1b443678880806300b429685270a5e14c42bf8b1713ce2c643ce80430da21b2c36786cd03ca2c846ea8ab3052e0a6416880f1054a0abc05b86670a7a13e409b85ad12e6158c000891311d22c8c12c8651027e032c0e0869d10fa2dac08e821b0aee07ec23a891d034e0de428b864f006206aa05bcb210afe2c5c58c879d13ce079458e847f0f5e2e741c3849907aa3e940708497016d038625b8eaf173a2c8458e89811ce635140f180c50efa2dcc6ac8d63162e2c6432c8d7716e2368c3c0821719822cb431884fb1b3e18bc6f082b105ba03c4168857f0f3a07944ac8dab04ce0b345648cd51bba1c6413f871f1316184473f89430f1625245ba84b316de3afc75c8ed30f5202dc32880e101723652070cb17163219646ac8d4509c22c5c58c879d0ca63bbc7aa8651021216bc29f8b230e863b9c53a82e91e82058a05cc6a1158a062a05bc1c10a1e193c1b882ed07021a1c0d3810f169d010e36884da80832bec335402d975a279c58b80410ad62c643ce8569163a00b4590852f0a5a14c433381e50086234c58b80410ad62c643ce8569163a199c05b8b210a5a14c414f829905a2036406d83370fa604dc09f8b228087010c4728337026e2c8c09f831f10360112021c52f005a18ec2938b1708ea295c2988b21016e2acc364856b163215a458e86670ace0dd407080590a5a17d405c85f50a5e149c58b802d08ea295c2988b21016e2acc364856b16320164296815917520f442bc8b9d000a206c4178133008502e622e8b9f0fc202e4247881b0af2164c0998005008501165cf8ba91739010e3fc81aa808302dc02288d3172a00b472e80b71baa35140f180c516e62c5c02288cb1b2a36843768cc1165a1b045b88d9d0c5e3784158891f0efa1e0410b87890dca33ac4698f550a4e14bc23a837501c23bbc590805906da295c5d6852d0a6215fc58c8d590cb21e7431884fb0e1e0104297863a808333540f282b9053e0a646e580f101b63774020827f0086399417085ff1d02160c5b7878b07061fbc1cf86390f2639cc46c827916ea1c7c75f86110e5a1d0c75d8ed30f5214cc1e982391d5e3e943a5812b1dd20b9c52182e9133e3d7c3e480bb01de36ac24b824b03821a3408781aa81df077c2f78ec50c6a1d4205dcf551e9622247ad875e808b00b4293852f08ea0dd40708b2100b20db458b8a57175a14b42bf8165163a011455a897712ea1ed422e8b9f01de036406d80410b8a010c0dd82e10306206c2c186b703ca0b2c18a8417032d) (ReplayFast.packedGroup 6 0x2c7c18885189157234c461829c8f7f2bec48d47739eda3e945cd47699eaa3d2c4448f5b1ee62e6a0edcedb119a076a1f9c8c3162d01ce58f831100e50c1618283f288b72c643b9845b0f7e1b7a0deca0701b2036c40d86550fb906d63b488aa816324e45ae4043963a298c02140a1861202840584035837a00d40da43f7811a10d41fb493d927a2c5a308c61116411d5e5928adf0ead24fe2a08b3c87773e944cf8a15127d0c7618e83ba92432c941e9866a923b2bec4bc418f830a063c34c4421802e004417b85f10841236636486f90de6024423a83f2916b2d5c590487f83ca059c08b87da89df356458c8b171a8a196427746dd91961b72137c1d504dd1ff67728a4282530984094457780ce15da32fc8571da23b9c3ca8a7505d23ae45918ecd1dc6197a3f3c1a70696262452f47339b3a22746dc88b48e3f04dc3bc82508de31b441c346d986220ff2096c1ab0a8e04b2034c56300d10756596877b1ac614c46cf81d50db20a1232ec3bd0cb909fe15c827e8d1336ac3f3464f8ffa3d9a27dc9db0d5226ba0e8c08b0d1107366b68d6f162e196458c81d10399121659288491351117e23289a48883212433b41ef83de257a1d3c6a50e6503260648b208747206c4538aec87432b7c353887e873f0ab40f2894e850b2cb43bd8d630a6218c427d84411b2a0ae41338b3684b3006400d801d009502160428351164102161428b23123a021412c89ed094e12a407088d91641096659185730a8209ea042c0851641077608e850d09a502163d3847f123a2c940ee8851109e07cc142892113da19d438f83a116461b3c4618bb10ae60b2c41080850bf22b5c5688485074e0e8c364873d0e7e117a042c92113da0964142891d0c8a11fc59281dd10a2213c59184a9094e1c7c46186cf0a6a02142b1881b008a187411c81b100a61a1c1e5864f12261bc44c886c6810b248429a89ed04b20a1448e86450bbe19d4165847f03ba07cc59184a9094e15cc1cf83a70bce17cc40d808504560abc152821b129607ec0eb80530ca909664908b23156a11fc25484a710360e1a0eec92113da1c7c59186cf176212a425387a7123a2c94142858f08fe2b5c33a85f911860b2c0b68581074215cc45d81e5103623545ce8821074e260437b85bf0b620e1c560825904721d6402481dd035d248659185730a8209ea22fc87b0ac6298c52643a790420e7c49043a38c9e295c1b8846b05da0e8c22f4259964a2af44f3856314c62934527887b04b2273c4ec86f31716193c4c683a706e1255e2f584bb08de0162153c135054d20b6470882c923b2c8c252857302da150429b46819ebe02ea041c08309a1107e195899c873f0e7c34043a989661e521d1c3a307510326064841e90df0b144374285850a2c82340c31707350e9e1d386b0850b0a1457d8b24850b2bec1e9828516450e861d083511641026e04d885487431a045904085859607944108573123a02142ca81ab07460e842f985e714ba0192340c681164612a423f809502da206c1c3816504720d9c52f40858ae624740eb85470356014c11780850ca9254e2a3822e929311fc02a80a505b2034407d4943964a20f456285b08fe3244c1df46818ae62c8c5c8827a8217079c08540af918602ba13dc16d0a6d07360e681aa82e31fc4340416982e205a213bc27b04ee06aa094c12904b924f62ea8d4492332464590470583ee1c12142c5cb094a07c4142440d882210341c84931823a06aa497cd9d1247284413745d58e1214c42ea883e8ed70cac4dc47598ed61d62490c91d0b291f4e3e98f66923b01341d281d69233121c49e416982d2069a2d8c5b117fa0aca485cdc9056114be29781a6921327b45204907941e2f6450549039036187247dcb2d11f523fe74a87928c6f2cfc31b83ae91f71c2429848f794f22c62102c1050a7d080e10282030416219c35b48d9903626022c5cb1d1ce618e42c5461185e218423abc8490cf90ad64778756851f0ad414748d183d6280235ccb1d122e276c21f427f966e1ae413f48c59dc60b9a45ec11905cd1d9e58c88e10ecd22de4c58e7e8b9f173c1e083dc90271de42f042bf95ba2d6a138c271057d0f6e2f883da8247048c0d748119022204c598488790ce0b0243ecbb5050921de08d863090d33a5442b461188ca1842432c34902c920e64188ada8f0f199c47288f6888336546ce870f088115267698ee689273db424943af9b2a0ae459f8266875328bc1d783a8813302642a44499964211fc24c417f918605fa019c9eb107200ca0f6caaf164104c625181ed02610b763c382dc842f085c16e47898f0e1e221e7c2170f110ad61e782b484e30f3c138479396de1e4a42dcb6f1d7d215e5b78ebc818b03145b942b19bc60ac241fcd7916e113b623484ec870307ac1c045f78bee2c923adc75b1649125e24b8b20830f061c58e45b98b722c92160c2c116411dc63b88b208ebf1d7c592465d8cba2c82078c0f1163920ee5c68b2088fb11f45904835970e2c92417c0f9147102d605a8b2490332d4458e44b989722c923f5c1eb0fd5127e24f8ad290032bf458c47d981ee2a72263c2cb098d0efe08083be8e3f07943ec46e98dd22c8205fc6951069003e05f800e8c232d6459041d98aaa248a08cc11903b1027e38f8610810f021c04f47fd943a3da23f7c5cb050904f63bb813c8fcf)) (q (ReplayFast.packedGroup 6 0x274142858f0bf2095c0368424850b2c7c313832d0e9a17e42124035964a2bec33d817f0fc60a142bf80350a8d0a166608b2d0ef603140058959127a368c3c08b2502fe227457d867b13d236ac56482b105ba02b447188d51ab63e947bc8ec50fe610b472e83490aaa2944527891f1e8217b400c84230e622c7c757858f0c5a13d424489cf0dee19cc6a28ac3050a12c22ffcb1d067a25822f6c7e30a8d16ee5928afb162e05fc33d8821163102b63d380ae805302b401481a68b6f09ac31989f88a9b1ec41b6ca651481018e031836d067a2c821b6c36d00c60d2458e8b21068a2bec4d087a7162d0db65908063052611443f7432794e62c62125c5150bd906862e48326824f0444093419b90f610b2034c5550a822922031c063163e0a4c0348b250b9216da034c6db00c6092c58e8069164224dc49c83cb0c562c6458f846506220ef422e887f10361f741ff83f880d3018c58f831104962c7457d829505262c8423289e710661cc41b680930cb6066c42780690bb6000440d836f0c4d066e03185bb04962c842a68b1f0622119458e8afb13ce20cc1b6809306ea1b6c3158b19077a066c3d38b16833722ec46a887f10361f74531821916c229345bc86f311b2066c0d089650bfd196e36d88510c562c64031824b16422c7c1de885108ca0c4458e8afb13ce20cc1ba873110fe206c3ee821914c62de44b28969162e2bec4198b1f0f4e02bc52687e511aa29442ff462b95f615344bc45ff89121d322ddc0cf164115364618b16870317241e08380885715042b98536870317c42dd431586ea11d418a43598df22d4a18ac371012618ac37942eb86221892140cb1f077a20a2125c0630a662c7a092c541005a14da07bc739136e1e12031c0631642036c06c80bd87a60e02031cb4d19822cb43bd8b2101ae33544ac893d018a368c5928b1702fe22746a288391b562b2415880630f7e099c6ca8713166e262c32c80db01b202f40318b2516422c5c46186db123a213c42880db0002005c2e289fd163902f60d3887f1ab2077c73385ff11c203dc14a8293027e04dc215866705c6216c46186db0b021e9c4d6853f00161e0416e8e810f161e4c3cb8b1d022e29944f38f5515f63bbc7d285a70f361ea47738ee314ea290c17482eb133e3de47af8af70f921da40168751062202f475785e10e8a2b7476240bd867a0a5414980cf0af20374183881b0d1a1f6c0928b190cb606bc0e0869d05da2c5c46180bc81ef2c845928b1700c6230c36d891d109e214406d8295052627ac40d80010b8a27f458e406385262c845928b1702fe2c64125829101ee21fc40d800107961b6c18a897303520a04031431583760c7c40d424b81ee2c9458b817f11862bec149829113ce092c562883d0d421a94197875d0c09092e59289e71eaa03dc6ad8b19169a3304596877b018a002c59080d719aa256449e8da30f022c5c0bf889d1a8a20e46d58ac905620b7446186db0b021e9c57d80d901b63bbc7d2829505260a446ca826710fe1c4c40d8b370002262c1e580af0b1e17e456e854d1d8a08e412585d9060e2c7418a883313e616544ab84230e6201640ef8eaf049a0c043ac853f1e820d6207bcb1916422c5c06d80f901ee03f42e28b1d10fe27f2503c47f08b9280659289e7086127f606d82390496206a4f9c307134200b457b436f82222d3a05ec0bd0df20dba4f5c117133127a66ad8cc112b22d2a091cacf024527962bf8a6303ad17b62fa899687e30fc458f42f794a6069c17b824b860e092a193c5ed064d197632e8b2093c7028c153480b83ca1f8a17fcb190cb6202c17f46ab8d5626dc4d7414f9046053c0e6493b83e224ea4dfc8491465243e3ce89e714ca2922436ca630ac6291a25ac555096a2c5a1aacb1914da05820edc3550006076a225c9bf121d0d667388e7f0f16112c436402f86b200ba4f0c34504f526e659083450f6921f6592820b10f926d6052825a92030f4c48049ad96322994329439393120e4a4d4ca63057d2696185896c9343279c5318a40933b0cf45094991963e0ef41fb425384a6094233bcadd08622f9c33b487d964a21f41b2498d94c62c724b5cb25094a161a36bc7470c9d052636481490dad1e460f5879086632c643338a7106611136537844c8b7f25dc2df444d93be113222fc34508bd1be604986f8839f12040e7494d808e069a352cb2512e60382348cb25071a16220ffc6910d4a07fa277cb2d09dd20e64a68b1685c30c8c17047ef8fde2c92416c24d08b9125e5908239092d14be06281e31a89028605580a084672e0c119427f84fe0a120eac2390a5d01a60e98068836b03fc0da40c7818e075220fc0f9083d09be063826e8ed704043b5409983d202623dfc83d0f7d010e07b804287ef0fdc58f46dd8dba2c5a0eec1dd164519ee367882c8c432ebc58e45fd91be20e219dcb250cf62fe4159431d86760c72085c4a90215021e0f4808688b311d422c41db83b63b622eac5d5162d10c65418b248847007400c81cc8617008c00f81cc85c317d42114259963e0c2c21883f88133028c2fe40778c420b82015c0ad005601da025c9b504b2026402543c5964a0ecc1e241c787ca071a182c305163d01e603c8b06888311045924281814e0a9a119c281051a08ca4b0c2ed0735257616589e087372c741b08b49073516c62d88b249237) (ReplayFast.packedGroup 6 0x59c11540318062108c41585b6845b20c407f87a10eba107a0f7c88500c903366a281e3018a2c740668dd5079e0a842ea811b19aa08b458e82fd162e0c540b381ee85fb0cf459042ab9b56002c13387828543002c6d18780845b030416682a083df2c8411c82aa819b0d0459080cd08da05920a9cb190f562c644708330803b2c8455a85c5003a2c8c0f881bb103612b445685f0803b171458b87a3164200742e28637163a2c5c54d8aa9155a2a8c4bb8975156a054c59187ea82a72c842e98b2302a62c840dd85c70f6a08b443381ef1631054e0f8849f0c66298c1a48b9f05fa17c43ba8153115a2c64256844485fb1d6434185e1140a1f443ea87c30af225144a0819186f21a144f74153826e1dd43bb8b1905960bf200ec637163a2c5c551897712ea2ad40a9801d1642033c2e3863a803b25dc4ba8b1702a6171431b8b1d15362aa45568aa3164225bc55a86cf0c8600743f58b22803b230c45d88e311aa16042e98a511646127c00e8b9f0dde1d6453186f7035e243450781910a221cfc225464386920d144d0463b926a26822e2c637163a25dc4ba8b1712e606c42e2462b857218aa31bcab5164218dc06c80db164602f231bcb2108fe1872319c275134118c63ba89b08c5718dc344460f949e190a304c6090c1e3dba2f6c4690cb916ee0f588ac815727b44f380aa8b33093c58c458d82060e343b5407580ea1b0a2c5c58b0b1a14821b2c2e9133e1eec340423f964a0f4c1b2400d80260034178823e88e714843768b150e5901ce58f847300e515fe18384d08acf2134375451995ca2c4a27dcb1f0116146227bc48f08b913be76c89c31db5094627b8250898b39cc58e86390f1d08a658e847f0451130e10089f51755030e236833d018512c624183d1070d0c5658c8d590cb20c52242c7330b0511164c48aec888326dc27d443d8ab6159c597405f8032008402f4425806a2c8a210cd45035910262778712833317e40cc43f38f161e3458a8e7e849f29c412743e9891a029418d842086772cb4318414d878e0532196c59916390c566b1853081932c84433846d0191081e7b384c3164505161c5820702890c3e58c88db07d1049e251812684fb2c74010802304f90c1616182cf165d0be60f282ad05390ac62228546852b2c9457d8440852736dc6e6429191b623b4598428b839e2da2142ca6d064d053e415814e84fb11fc2ff426195f622bc428884f00d906b66ca826703bd067e2f888d0833b12f458f419995be28c209cc035164503de28a899681570be459240958cb22c5a03ac1390d45019634e80f680c71c641338b3680b32b8c4718a610cf100d60318035164a12b4257881b164100d601a80d9164100d601a806313da0a4c14886db05162c8406d80cf01ae19543ff8a5315f6016455a897d12f625bc0e98b1f00ca26a42e9844d134224e403681990aaa0d241e585db03760cec40d8465062206740cf8305124a024403a4065806a0a2c36d82910526018c59080db019e035c032805880eb0fcc1ac4065963a25bc2998b1e80b3195457d8a530b1222bc427885100da2c7419e86550ffe2bec5298589115e213c428806d1ce62c746608b2d0ef603140058cd512b224f46d1878113da121444e86771b562cec15882dd04ce365450085df11463bbc7d28f551ef2397448f86391cfe1e3c74a879300ca11bc2328059163e3abc31a88571e821e5c33481ad13ee29d4773879b0b16399459b871310723512032c65515f6294c2c488af109e21440368a5315f627b42428b1d08fe117411c8413082a01e202ccf67158613140324035806a0364590403580c600d425684af10362c8201ac01d115e22cc0318b251f4a213c4288b2101b6195472e806d003a20f46ca80cf19822cb43bd80c51b42212449e889d1b562cec158891f1dde1dfc133878305ba3de401a88af115222cc7628b1d1ce614cc31c8e7f163e3abc3c78e95096601d43bf8dab04ce1e0c0678cc1165a1dec0628da101ae33544ac889d05620b747398b1d0c721e3c259891f1cfe3a547628035003a22cc031829100b2197c2c58e65166e1c4c41c8d4480eb13bc3898b371cca162c32f89cb135a2c5a036c5631341016658e847f1db223342ff80ab080e102403c881a806b0a441498063003a22bc01a88491042098458c87e3026e01d453287670796000440d8b20806b018c59284ad095e206c590401d803a1e9c58b401d803a2c5a014c3490e610076148829300c62c8406780d901b619543ff8a5301ae335477785bb19822cb43bd80c5001624f46d18781164a2bec7aa89ed0db605fc33d8dab113a27a456482b105ba00a400e8035087a00845928afb0cf62c647628059164a2b4400e802109be2bec05688e311aa230c7d28f791342174c1a4855514a2293c43d8f411cba13d431d89d9061a247c1ac83150f1a0bb42cd8e711cfe3a543c987950cd206b44fb8a751dce3b4442b8eaf1d621c044ca82b280b32c7423f83170bfd00d62c7827d163e177c187862680532c8406b80cf01b6018c06c8a53164a2bec33d8b19015a230c0bf829105260a5432a87ff19aa3bbc2dd8f5513da1b6c01a813700ea206c0148239012a02ac03682850ba615543988059163e11d42c785bf11862bec4d085d30ac6294452787b909ea1f54364428580322c7423f82ed073501b65928afb0356))))) (q (q (q (ReplayFast.packedGroup 6 0xac458f84a70952206c07381fb130619541af836106d20b3466a8b1905360d4423f8169093a12947d2898108ea29941688b830a82012416182cf070a0a8400282a301d60e54012836301d2199c29681d681d30ac458f835f094e12a440d80e703f6260c14d80e908ea234c1a885410caa01241b08b1914ca03ac1b482d105860b3c5c1847f02d212742528fa513020b3466a89ed070a0a8400282a3072a024c1bc869706c600942a38463036213e41c581a9026e1de4132825506a2251c1c842558772029c12a85e70aba158c27e43958a8e2c64343837100ae252c1c585e70ba204dc3bc87f9126208ba1c8c52d03ad0e1658c879d0ca50a866ac8623054212c458c8659053603a466089590d1e11c4317800b0f0237542c182dd01d6234c5328f551d5e2c7c1c28b190f3a0bfa1c2c417035e143c0498e5d0d0e159c02b84b307161de46d58f411b6618e47778e5d1baa3abc1338b091a8a399404f85750c1621a429087971d721e6c33481630576169c6ca838511e20dc21b4c4a70952206c07381fb1306119a1b0c2cb010a119a1afc4a70952206c1a881648547132c26488f112a5039e1a884a70952206c0b281e506a2129c254881b08fe0e1c15182cd19aa0a841658d590c4612c458c865901ce33044ac868f08e218bc0058781059e0b0c1688475012205a41588b1f06a2129c254881b130212947d2849d1eaa3abc2a0847f104a08e477784db14ca01241bc864d0126105c72e86870c7211ac3c48057071618fc3bc8dab1b66099c318856709660d7c0488b1f158a23c4110818b16aa0a6a1afcd95088e1f1c732857510d21e5c1af82831a8a375431582bb043e162c75c879b1dce29d41748f4102c50d7e58c8a65093a27b458f829b0d9e1e6437b865115f6063405642a381ce0d4423f84a70952206c1c384750122206c455837901260d441ea882504721f9c14b82a30d0e2c64470879900ae29941078144831b062c5438b39031a1aea158c3bd08fe0d7a13dc3510ae609ea14ccb1911c21e6432841a385a2238414b4169964a17c4490404982ea0122071c1fd0aa103461318561056101c614f8b9708cd016e052884516fa2552007c3d507a20b4c07181f3001e262433b40558ac61fca007cb1700aa0f4c1de8b1f05a6038c0f98b2515f6213c42883d1091a1e9c042833d00da003c1e983bd163e0b4c5928afb076a2084270812f081e1f8c13185fe801f08e4068894915d6024c00787410d9e0da4364405587a60ef458f82d301c607cc5928afb076a2084427885107aa0f4402a848d02d22c5c3d3806d067a01c44108afb0f4e01b41ca840f07220d840d1805b053226d21cac641147e068c1ca4071929201c427087e3081e098c2ff446195f60ed2071c3d507a2262406b83d3164a279c1de8b1f07aa0154246818115f60ed448085f9014a138407d834d04722bac3a0804501c6024c2308b168237046c298883f10d60cea33bc0d705a60a5a331c56510cd197e24786be8cbb1df458482668cb733544ac868e8c97351405446439a8a107a2fdc6d3118617ea31dc64b11e918de258889c8c670cec22344eb965e28bc27544d389ae2e4426946319b56099c6d9890a84d7397443485d512da39ec185826b1cca11c449140a9815214c441f886b10ed188e1508d63107e0c546a388768bfb2c5c6a2865911f503363bf80cc81c312142588781113a03822eace9710ad171674b885a8b6f3a5c3c9458d9d2a216a1f9c98b07e515d64c58e808acf247c1f9452f923e3a02261c52f1b4112d62978da2801714bc00540c5818a3682258c0c51b451216062800a885720e4387441f90721c4a1a5c8391b3d046e5968708818f2cb43bd40a982361c22031c0c700c5028605480a0867f0cfc21542f786960bda13fc0c704fd030e0618b2086532c744868328878327c4318434189622c82006c00d1641017e00f805e83cf079c4f541a187820682192c541096906d608181b485fb212c20f42ab81fa163206ac9770acd016657c8058805f0354017404381f2010a127c0cf164108ae72e8086842f25cc3ab40cd8f020332079c9bd008103862c18216819b121410b40c3868a15d2043c087162d03066d582670f05021e297800b064a030c6ca80cd05560f3c3c48dd50526368c0438afb127a046c66a883d0cf62c645908b2301820ab411582fd01e605ac1278565107a02b439186ff0cf62c644c488670002090426180e0810f021c59043259b421e041e787891baa1ccc5908324866324e41a04325810e05fc1494285850a2c62190c34715d50a8608d877a810f0cc408d8cd5010e0c540f18d44849f2c7c178807281e72c84067846d19aa0b4c548816b02ce0c8419286bf10ce03cc38240cd819a0f3c6ea80c30f4e093c6ca87a7117e2bec36789be849f0a841278b1885432c8406782ad164a08ac17e816b064a15944334087964a0304156862305fa05ac190808710ce0c92066cd95054216dc066883115f6237c05640cd964a033419845b7873e335408d85d51a890d0633187d8819b033408d43318baa3512066c6e919a9030e58e8d4503c603140058b2106822c740668d4503c6031419885b71642175408d80c319a916de1508da30f12227458b87a7164a2bec2fe43419b2a36843c087890e66175408d80c319a90a4e6d5826705250cc60ad8b2085fb) (q (ReplayFast.packedGroup 6 0x3263678077056207f41518b2116460f1c2e485f108ee298c25c80c9162d0ac6592883d15f61fd458b42a396422c7419e842505810a862388630853736cc0e54077915201da00bc017002a219c30842858a421712141ca0f02be281212dc34504b500fe01f836a83a3399414240b99cba2cac05c81cb1cc90156531805481c711c40e8407780ee2c5c58f8533163a2c8423283bd0f4e038c5918b1f0a662c7459083bd0be2298c23b80c902d1038e5928afb02720bbc2d189a081931e9c57d813901c62bbc52040778e3a1c1c5e986a116422304591828316461c1c5e988d511c61a8459088c101921bd403b816885072c9457d86ff13ce250c1eb897503a600d4141825b0f6a011437a407793a2273c5908b2315f62b144f3801d046a01dc5688a590fd6066c58b40c996462c841e98565017a1f5c00880c88533118459242858aea02e2141c28310762c7a141cb21068a24d4022867284f725dc4a1426d963e0c442e483fa84b70d2419e898d148109564f685290aaa174a07ec41f167e397408789a5057503e607c80fd0bf508d62c7801d157508ce6d582670bd108be3a384bb0e9e193a10fc267125d07466d981cb84ce2c220e3cd950cb90706732852e83631724371419591de1d0a018cb3f0062027a0c6cadf079905560aa825a830b3b1408c41638b3e18e458e414591fe02442db414182360c546a340eb864617d42468b0481cf2c8c0d387ff022e185a06ec65910ee111a05dcd590c4502e643485d501232c5473d404994ea3b8c52183ba804b0094590404181460f0c0e84025804a2c5a01ec09d0bce09b412b4025817201040f280df0c7233546a282b1009202e405d8141008200940f280ea804b37542a0802504f63304063831509622c6432c8d59021a044c300868f08e218bc2c18e5d1d5e09bc0a287eb1f4a079413380490a82009405c82b1163e0d4429b802d01760c3418387390d3a0704124892d1eaa09ec58c879d0a7201046ea809102d211fc0738475173a117406e881b07ae0dbc08b82ed0356156437c803d11a6232c03884eb0466126c2ef89cd10e9039e58f8105021a14fc7578cc1018e0c542588b190cb2356408986010d1e11c4317800b0f02160c16e826f07e612cc3cb8e5d1cca1a7412486f70b42037418989811dde3b144788ed11b2a0ebc3058f410b1619a475c81630576039c2d341459cca15d44344141855e175c2a240eb85860a9414f40e78b3236aa05dc0490a82009405c82b1163e0d4429b802d04f62c6429c892d14ca05a44f38cc10082024423f80eb0092150401280b905622c7c1a88537005a092413d8b190f3a24b4532816913ce0104757847f01ae036c06e8cd5017611d44e789d108ba39741eb83d1047218e445380e7158a232c43a85810282236c5e088ed0bc606bc0c48195138a21ec0e38b30828319440ca8185141604dc09f40e786de2c643ce813f026e0c3c07382ff0396148c36f40bb8a82009413d80491982031c18a84b1163219646ac80d712b2335434784710c5e002c3c080411baa160c16e80d901ba036c05c82b1163e0d4429b802d0f3a24b4532816913ce3abc05d802506360f442ec40bb834e229c0dd836f1cba18e42b384b30136365409f865d026e39942ba886901ce26b417f81cb139612ec56f8add0f2e36ac76280ba81d72604022829b04ce1fac23382af054a3e9416882cd0876351466a85af1d5e031c18a84b11baa23c46ca80cd0e66160c58c86591ab2256413f83f309660ebc733857510d21e5c3ce82ff1cba35644ac827f1cce12ec7aa8dd516323abc305858b1d723b4c77380eb0ef236ac15d874b1dc60b9c1748f4102c503ae7aa8d5903960a1456f8add1ce636ac76282df021e046417382e506c9039e6ea8b190cb235644ac8cc10d1e031c18a84711b2a1974258862f0b0639942ba886900161e0416e856709661e7416888e517820a7c6d585e311a6272c2c084bb035e178456e8ec50f2e02ea04dcb1f013623c205dc9590d1e3d546ea8d9504ce1fac32e84471f4a35147328b3f057615d410f874510d2162c76881191dce0b9c30382e9133e1eec7af80bb1dde1d4205cc02502e6209405c881b0636176205cc82508fe0d441c340918be60b3c2b781ce809301041a880cf08fe0e1c41282ad053501061a8842502ca11b41a8842508fe010441283868083039c36782b1163e11d40748541004a09ec58c88e102d20d4421289810f3205d402489e714ca14dc496829915f60104056802d000a07cc0c68547012208d41b3828301721a1a073c6cf05622c7c23a80e90a82009413d8b1911c205a41a884251302279c5328537125a14e414c8afb008202b42b7802d03e60634048846308d60c1c0fd8a2f034e08d408b855d0ba208ba05cc0570289009625384a91036039c0fd82b1163e260c1af836116320094532847501d60ac458f84a70952206c07381fb130619541af836106a205a44f684a5093a26040248b1914ca0094470879905fe02e40f28005022605042a388d30506051402b86670d0e024c231836303ae15742f385d1045e048408e847b0b2a2b7c0e540eb853211b4074c6cf0ded02e63608b1e804b129c07381fb13060d441588b1f0952206c32a835f06c22c645328475009205a44c084a51f4a12742a0847f06d20b4416682c3059e33541c282a10172) (ReplayFast.packedGroup 6 0x2c720fac3e703ea2c821f3c83b163d0f86489832b03ef29c40c64079963e01e40fb8b2503e22c8c590833981b2036c2fb41f780f22c8c01a81f6856b103c12441f7962e01e458f8b231642036406d81f714a6173a0fbcb1d163201e459081f51cba3de47588cc1018e365406281410e6637542c18d9d0cb2356406b8cd512b21a3c32e82cf1dde03341fd84b31e822c8c58f8e7103ee2c7458c8079164207d472e86d1105e1e745368f791d6233040638d95018a05043998dd50b06367432c8d5901ae33544ac868f0cba0b3c33380db01b23bbc06683fb09662c7c738872b1b5608cc13383511d720ad46a281da856b2c744ed80091e823d541e083e70d720ce42b18af101f21cd20fbcec506d212f444582bd14ea0e2c119835107c1076e75880c71b2a03140a087330b06367458c86591ab21a3c32e82cf05761d2c18b8a7516462c7c18880cd07f612cc2ed8f411ce22c741f187ff03ba178c4b681db0bde1e5c5228751057a3d241b0876506ae0ad20facb1f08ca036c06c8b230622176c2a083450caa185c08b82f10aed01e658f8079164a2c8c25281f703ea221c59044a5964a2c7c1888b21058211941e38347079212921f3c3c10d2101e627e8b1716462c7c1888b1d163229b43ce8b2108ca0f242ed84fb0e060594312848f090610041a4886708060f9c0dd81170cce0cb447e84d10bc60ca42d982d100f1148e58f8b190a460d2435c452388ca0592287c32501cd0df652287fd119a0df43a244fb963e2c643ce8a6d08721c0a1e4cb1f079213ea1c5cb190ef229c433388e5071513f641d8b1e89f33bbc1dd44f38f2e29143348470867312f423d4141818e050201ec4a1007a01820d5c339035513be25a889c89d73d6c270c34b0ee50946279825089bf229c22244db89b62c821d0cf79074102c658e838d135602c219cc31906710e467a4839089b711b401980cf02ca033c473895e80132b64004448d8f8a0e841598f671ed209c428f848d04910e461ab88ef0721134e732836906de0eea1f0ceb907c1132e1888b2287c33b345228f4906ae23bc3aa83e0890b0acc24244939d721522245cb431ee21d543cb8a450cd23d241b08f5b09250b562be82d5091513266a2811a89833de43aa44b98cce1372252c5c90f6508c61188090893708c40a2448d83b6103a1e6c7970a920af41e643c385660f0a242c391051d11ee3cb8549077511de76682e7060502a60548d4487431f141d044719e920d841a0839591de0acc1ca43e184920f82230c24904e10f8613883e108571f141a583e31ea9103e52287551e9223ba139c27311dd0ffe7a4834087f739742b343d786123b3433482fd079b1eec53a82b316860f0e1478f7107210eee3348a750f762d0c1d0c2b31ee20e5613883918eaa0922172c5ef1dca0b921c7cee30c0d0d9e3a98f6e86c3267c3de4357933e3d821a5c9f70f790d064fb8f60862f3b4c77443099da21e7a17eced11dd10bae24287808017002c3c042b39f4a1f3213ecfa50ec509267d2880281a3034459141cf8be6073a11ac2eb163d08be18b8b20829b05345924017802e2c82105c6d5041508b613e8b1c83d3134c591404183d2010210bc1d30855079e25181e681ff03fc17e41d382360d2a0d9c49d0ad60b620d8c075030e06ba0c7c4b30f2d04ee03081c9036503e636b8749045d026e59283c7036100ce11a81ed164604ec58f86a1046a2c8404d803313da129401a86cf162e0d1402280f9031e0b2c36086a101f221544608ac5107a25dc4ba89731142074c547418f958a08b410b41518af20d6209dc23516420ef409cc13905dd026e0198235164a1294591407796420d5c1a040338d9e08d4590803302da0b2c3f44033846a2c845918025163a0acc01a816d118220ec57d8345163e298c02281250d420d843398077049204ec30e85a1091e05440c781af0066026c58b42db963e0c243ee83ff07f5082e3d289fa8343082c0d042d98a822782159c23512d62c8a0e7c2db039d04667aa8ec502321d145218f491eb623bc3aa83e104e20e3c3018f6d11123d9c7b483670ea1030600580c0854721cc1d0405b85b2016a14dc2b305460a6a158c82310560ac21b7cec506dd0e1623f833d15d10dbe3e780911da10da6762879f0f2a3b4425e8eaf03a102462c680910b890c6e2c884ef063508d611a8b250be22c8c4908b2086cf28841b2c51f13950c6e4088816862f120c5404235846a2c8418b83bd08fe0cf4232845c862f2bec11a8b1f16420d8423f84250c3909f618b827c846b2bec58e89e714c62c5c5918b2106362c5c3d38afb163a279c531842d14a2183c41e8ac5046a2b5c568836513ce2bec58e8b2106c2298c3f980cf0b8d0d9635086cf15b613d446a8a37139e066a18dcb1f08ca00d418d436187a60f5c4a1435f8e8203ea1a8ce671cf6162a18dc8650fe5008e011802116150b9e082810702c50b7e089811502c5006e00c801b16150b3e72e81d08567351408d42b1953e07320c2c185148509ee5928add10f1081e2398eb880cf3d9c10384df0982019a0e9c2fb026e202a064c81b02c901de0648b1f00ee0ac4592883d15f6279c562827b056625d40e98ada81c736ac07142c3867a109424c42b18d9e2c8403b81fd056220f457d87f5162d0ac63378b228487245c5318a0f02be090a151c34b1a89))) (q (ReplayFast.packedGroup 6 0x160c1fd84b3163a0e2c02f8b19163a2c8c1678e5d0cb23d047388d95071608cc04a81e5059a3ae4061810f0046006c2cb405f9b563354133805e803f39c472e8e651cf62c643ce8b1d14da025429088e51d0e3a24011801b168a1db41d6880f003e0474286812c81870f8c3a5831714ea127c059863509e502ce76283690e8a19a43fe847081432c740178b19162e39746ca8cc10282367432c8dd51ab2351419d865d1cca031c06287330b0639c45958eef1ef23d0459180cd07f6010475784b300f23d54050802f1b2a33040a08d9d16322c5c32c8dd51ab2351419d865d1ef23d0459180c7018a0334399858307f6010475784b300f2397458c879d0cb22c745368d950cce0e2c2f181e50466025437482cd1dde2c745368e7107d6029405980c30731028666a81bd12b20e2c762836904ce36ac04a866905760dbc45e80a08187104c38f40b39eaa3994595836906de134c3348a751ece3da45a1851f0f8a25b4087811881432d0c3e28118805f2c8401780d712b22c6458e866719aa29b47778f41164633040638d95018a05046ea80cd0e66160c1fd80411d5e12cc03c8e711ab22c5c6a286590f3a09fc31588b71cce39ec2c58eb91cba02cc59080d916460c7c05040b39eaa06f42f1838b1d8a0dbc1b482671b561fac7668a750cd2082c5a187450165028640d898303cd00be58c8b1d14da2c847778f41164633040638d95018a05046ea80cd0e66160c1fd80411d5e12cc03c8e711b3a35640178f55014236ac1338db316122c5c6a288b7059e19643ce833b0466399c73d858b1d72030c59081e50ada037c0ba8076818733540de866712b23b141b785e304161fac1848ecd14ea1d143348b4301671ff43e28f4911de3d6c13e82710492184c7b683671ece3da41b2875080ef01dc24b40a1963a0e2c58b402f96322c745368b211dde3d045918cc1018e365406281411baa0334399858307f6010475784b300f239c46ce8d5907c600bc66a866712b21a3c0508dab04ce36cc19c8b3f1612399c58b8d45059e39ec32c879d0416162c75d874b062e29d472e80b31d8a0da424f87450cd21ff41a58f4906ae23bc13e85e304e209243098f6d0eca1d4407782e70a7d02ce77780c71b2a03140a087330b0636746d98b09059e2c646ac868f06722cfc7338e711cf6162c32c820b1d761d2c18b8a750f3a2c743338b2307c629b45908f41019a0fec259863512de1e5c52286691e920d5c477849f122e2b7435c85e3088228ec0b184e101de1d92050cb1d07162c5a017c0791642120c03b8b23093a15041a2847d07d6030c412846b08ce049429b8507058e0b5c186855b087a17942e88ad509ae045c24b802f04ee02cc1ae405f9cba39c458e8d5901fa2c62020c0a11eaa017c66080c71b2a03140a08dd5019a1ccc2c183fb1b3a356458c8b211dde010406b80d901b633540de89590d1e12f458b8ec516322c743338f41164629b47bc8e711b2a19643ce838b0bc619741198e5d012a22dc24d8e6706d202f41b784d30cd229d47b38f691686147c3e2896d0566043c09982708083010458b41bd93ce2c741e08add048613f4365871a8267092475d82730ea9010659089e716462c6458e8a6d0f3a11940208b2108ca0802020c6670bc607943818041077a059424785a310ce0cb419483250376045c2d986170056068a050cb1716422c8c2ed8b19163a29b43ce83110142036406d87ff071607941de831f0bea0754073813303ce045c295854f0a960a3428481e906920a1c272828a81432c8c58e8b19164211944f38a6d077a0c7c0b2804109f5017e03c81e516460c442a085db164220ec1de834508ca036406d865512660494041811713060a240de805f01410bc623283451646176c2a0849d062204944dd817502e62a2404682f107f90e567b884e082732c841de813886c3256415d40959ce236541a8809504650ce6223892b083d0b962238267167d03f615d881501f908be1ab83610785082e72e82ba828f2c640a38b1c84032c841de822e832b045c4334079832a01e40f98b23163e2c8419c84a4832b2c8c58f8079032a2c7458c8b1703b62c841a28465006a05920fac6650415076e3cc884f10a22fac458861b105e08020cacb23163e2c847778eb11982031c6ca80c502821ccc6ea85831b3a2c6458b86591ab2351419d865d059e2c740fa8e5d0f3a29b47bc80cd07f612cc03c81f31e8239c41f38dab0466099c1a88eb9072a3ac47388d95198205046ce8b19162e19646ea8d591a8a0cec32e8b1f03ea2c8c1888b2108ca0f241f3823306a23ae41338dab1dde031c06287330b062c7472e8e6516561e745368f79019a0fec25985db1e820f8c20080d701b633543ff866712b20aec0ee85e303b61d2c4b68ec506d20dbc17284bd117a19a47a483610c120d5c0ca4401963e2c8459189e7062211941e48b1d14da0ef418f84fb02c90e567aa83950da2035c66a866712b20aec2f1874b062e29d45a184fd1d8a0da425e850e872b3ac473883511d722c8c58f8311164211941e48eef1cca2cac2ed8f410a463b141b4836f097a1c0c1de862502ca3b343348a75148a10041a38b431e9208ec3e283948a1f1d143348a450ea21f147a48889032913f658e866713ce29b41e08add122e276c38d86990e6a274c2bc44fb8b460d1c28743e78716) (q (ReplayFast.packedGroup 6 0x5046ce80c7018a1ccc318857505d60b741f980f7084a279c2a683491dde2c8456e88c30cb236ac7bc8f410c6a163c45881db047a024402489590b0206b466a848708ae12dc2378eaf097605220cec533163d01267778afb1ef23d0459186350b1e1e5c0ed86690b4e3aec3d4854900910666660865a82a72c6429f831b046d03ee075810e80a30144591801f01db2c9459083d308fe161c25684af10361872075cd950bd6108c172405180a237546ca8cc1028236746ac8b19162e196407d8b191982007c076895900a2054c58b865916462c8424f83e3018e365406281411baa03343998583098a3bbc7398ec51e82356445b80f71a8a067447281f50c5633540758b1f1d5e0b3c1848669033208f475c41f59ce622dc59183e31dde3b147bc8f4105c6399c048836f061229d4334834b056609c412487551ee20d047a485a7030906766ac833b018e03140a080cd0e66160c2628e73116e03dc58c86591dde3b147bc823305c6399c048836f061229d4334834b056609c412487551ee20d047a485a70309066658c879d1ef23d045918ecd062e29d41a58a651122194c159853f04e229141c841199d5e04620a9cb1900a237546ca8cc1028236746ac8b170cb203ec660801f01da01440638d95018a05046ea80cd0e66160c2628b2300f639cc45b819881f7197419d8d4481ef18e447f40b39e822c8c7aa8a7516860ba43e282b304e209243aa88ef1e9200bc0ce8a4480f70794590847f07a617c445684ad095e206c30e406b9eaa3bbc7a08b230b4e14cc3d4802f163d0146028817f162d0146133806b00a2335457d8b1912b2007c59080ed1ce62c8c6ca8cc10282367406380c50e660bac6ac8dab0c6236cc20482dd098a1f1c45b849f162e196431c88ff01661082035cafb164203b400f8d951982099c2998b1f00d60b0c1da406b818e03140a0873305d639743c48e730c721e3c5908d9d1b5618c46d9840916561f1c161819880a3007c6608d9501da054c1918b2108fe02942fa89a707aa035c0f282cd162e05fc0fc807b01ee0d34028806b01f5054e57d8b191ce62c8c0a08d9d018e031439982eb1ab2279c72e826702a618e429987890f1e2c7c33a8dab0c6236cc59581990f8e05820f3ce5d047a39940a341999dde3b147bc8e5d047a18e42998e65012223fc58f8eaf0612051a0a9cb2107a617c41f485bb095e0cf448c40b39e823b1473988b71cce0b8c048830906de0af47778a751ef22c8c72e85a70a661ea458f8eaf01660f8c0a940ed96462c840768b250b960f4c1f640ed803e03b42998b1e82eb2bec0ed867a81db03b46d5838b162d03b666080c71b2a03140a0873316462c840cc80ed02ea37542c180cd12b233541338eef1ef23d0400f8d9d1ab22c646d9840916122cfc1f98e670aea051458b86591cba14cc3058eaf0b16171475c80c303ab0aec6a2419981da2c8406fc0a5059a035c0f28b1902ea037c14e87b70b320bd41cb82510422083427481e881db007c590847f164603b42e583d307ba12b4257881b070e0e241ed834c81db03b46d5801f198205d46ea80c71b2a03140a087330b0603341338eef1ef236746d9840916122cfc1f98e670aea051472e85330c160da4757858b028d03b658c866713ce29b406a8ab101da07da0a3cf551d8a3d040a38b2282eb2c641308174803f2c8c00f8b2503e219bc5904161962e351432c863282a73b1475c8ecd1eaa3d0459188bd0e8a2d0c3e282b3051e09243aa8f7111de3d9c7b48f490a3e28844e5838e828f0dbc75c8ecd005d048e1a88eb8821312ec07c864f0d3a273c37a40b59d8a0dbc18483ba80f31f4c07c864f0a16273c4b189d50d61007e58e801f00f22c643d88a6d11c2058458b4079963201e400f87b10b322c7203cc0b5163a01e400f8b1914da1ec447086cf02a60754428884f0ac6051c4ef89d913ce213c58b8199109e2c6457d88510f62186c4518b23006a158c5368a4d0cce200447086cf16422c5c528833107ca1f2c1e58abd0d920d1417887390246011408488e883ab2c6457d867b162d054e591815283330cc44b94153963a007c0a98b1900f206644bb89730ac607d458b419996322c7400f815313ce01e453687b1159e199c57d817510a2186c2b18b1d16420d143678035114604e402287f7035e24340c382f3150e06220bacafb0cf62c5a0a4ceb9079902d605a801f15f62c643d88b1d14da01e44f389a1126e24e41e5814903ca1ba458c858f033204dc333853c8293007c4708b1882673d547a08b431646105c2f58a451ee23d247a08b231eaa17ac27540b5963a01e400f8b2101ae0d141208b23162e230c16681e515f62c643d88a6d014a1fac022866707d602ac099853d0dce167409b82530bf21fb405a88511162158c41780f507961f2c13281488267238458c412d92de2c643338a71122e2b742f18441035d03f658c8a710c7d03be0ba80db08cd02863a5848a812b18b45224041945a008c00d804080bf3d241174041860a165a017c66914ea2d0c3e283bb05663d9c7b482710a3e288412489cb081d007e7778b21163200bc7bc8f41164633040638d95018a05046ea80cd0e66160c1fd80411d5e12cc03c8d9d1ab22c5c6a286590676397432e82cf0142256400f8eb9018636540a08d9d163219646ac833b0cba031c06280cd0e66) (ReplayFast.packedGroup 6 0x12e05e8b25003e2b7c0048b1d16422c8c58b89e701da163c4258eef0c6a03544b786391ce633040638d95018a351408d817f1baa03343c787330b060cf44ac8f551e8208b4299804d001e3abc7bc8cd5096603dc16787970cd208f475c83cd00f63d9c7b485a7143e28840a785790c56356c532873711ca012c2d6866110b903b60768b2081ef36546a28217029503b658f8465163a0cf423f83bd08b9007e58e8b21067a33040638d95018a351408d8733162e02f4592863912b239cc0048b231dde05fc6ea80cd0b061e3c00f8ec5001e14cc66a8b1f1d5e085c259814b116e0b3c184804d1ef2079a026cb1d08fe0cf42b982d90952129c40d8165070e0f5411c87e700a60d8c0eb401f817a2c9458b8b2102fe058431a801f0da22c7431c8e731982031c6ca80c51a8a046c6ea80cd0f1e1ccc2c18b23001202f4777833d12b23d547a0847f001e14cc3d781650de23354757846308d60f542088413042e12cc4c480f707360b540a582c506c608f416781bf14be3ae407d8f7908f5007e58e801f074a0024026842302c218d405e8b250c7239cc66080c71b2a03146a2811b162e2c840bf8dd5019a1e3c399858313ce0cf456f895908fe003c29980ed092a335475787791ef2085c0a584b3059e356c11e8797075e124c035401f82c202f459286b3162e2c840bf8dd515e22bd40c08f790c6a2c7431c8e731982031c6ca80c51a8a046c066878f0e66160c05e8eef067a2c5c4ac8f5500123d04591822d001e14cc13c8cd51d5e085c259814b059e1e5c11e8eb90a9211ec035801f0bd603e459f88c91056193c15c89d708aa356a0c0cb2300122c74590833d0ae60b6425484a710362c7423f83870472014c2064161963a14cc58f4155855e082205ecb1d16420cf4591849901b2036c05e414b9612099a048c5a910fe0f641ef881b0725000e00180908293042c40d88808143043c050412d8a42162c01182df029e0eba007cb21001e22d2046cb1f0bb6023421a83bd07e9047e0c08b2081f705b432a833e81ef119c590816713120d343d740ed93ca114c1cd40df92de10c203ccf411d8a0c243348f551cba2c8c732823d06de3ae453a807907ad030e06282ea81072c8c2ed83110e6226ec041844280970cac02583c48123006c07d407b9e822c8c2a4874b14ea29145a18f490f8a23bc24240799d9a2d0c7b38f690f8a147c51082b313960ad4147405f9cca222c73d8a750a42138c02f405188ca0f22025c9150319007e07c881f0bd5002600f80091646009201dcabd023d00260048b2301da007a004cb23003e01ec00f8091163233040638d95018a0504399801f1ef201440048079162e19641758e5d0f122b846ce8d5912de030c6ea803b003e2c8419e8b190012035c2438b9d00a225bc58b879d14ca239417f8ab10eda1c9c38a83130dee226c28c403b8076160c32e8cd50f0e159c7328959047a15d407b804b0b4e18ac6a240918a662c7a025ce650aea02445918eef16423d0402540c395f623744cd829480f3007c03c8b19162e1e74028800915c229944f388130ef21cdc4b7875f11ca0354328830f11ee1b7c03284f103520ecc406888f15ea2e8422d8b310f82273c0a540798a662c7a004ccc11b2a36ac13381411b3a36cc00487c71ab2058458c4009803e002403d8b228093330466a8360801300240248b1e80bf1e5c522866900bd0126299801e80132c8c004801f1b2a33040a08d9d018e0314399863105d60b741f98e5d1cca15d407b86390092375458c8b170cb23de47a08d5916423bbc01d82330c1614840488079003e030c2998eae8187007c31c8e5d1cca01246ea8b19162e19646ca8d59007608cc30585211d7233046ac8d95003e3de40a08d9d018e0314399863116322c5c32c80491cba0bac16e83f31cca15d407b800912b23bbc5908b231baa099c6d58f410186037c66a81d480f3169c025cebb0c8e030a01dccc106763512004cb21163229944f38f5500a218d400f8d95198205046ce80c7018a1ccc31882eb05ba0fcc72e8e650aea03dc0248dd5162e19647bc8f4116463564777803b1dde279c028896f15ba1d7c58c8a651eaa18d400f8d95198205046ce80c7018a1ccc31882eb05ba0fcc72e8e650aea03dc31c80491baa2c5c3ce86591ef23d046ac891700122c645328051073204dc4f382bf1dde007c19e8f550c6a365466081411b3a031c06287330c620bac16e83f31cba39942ba80f70c7201240f28dd5162e1e7432c8f791e822c8c6ac82cd090e035c6a284b706763abc11981d10c16148475c847b1ece147450f851f02aa000c09640098332199c4ed8009088208cc479860b0a420244025847b0c8e3ae201dc23d01221e5c334803b0f2e0cf46ea848701ae351425b833b1d5e08cc75c854900d500ee0cc82330b4e3aec3d4847b0a9223147b38b4300761232025c079097501260248b1f0a66007a024c01f084a2c8402483851d5d01266ca8cc10282367406380c50e6618c472e8e650aea007c0288b1700922c6417582dd07e635646a281e501ee052411e809116420cf4777896f084a2c8c4618afb0f3a19646d58f791e823ae406185890b4e17d402288e1116226b44ac858101d206b40d78cd5000a0b34025414982ea2c62024c01f033a007c58c8051162e35646608d451eaa2bec72e8e651b2a)))) (q (q (ReplayFast.packedGroup 6 0xf3c00f80171dde298c7bc80d516423d544ac80091e822c8c0628d4502361ccc2c1856700ee0d2419e834311ce0d1c7388b2b00f605bc0b389890a56206c11c8569012e183430e8cd5054a0abc2478479090203dc03881bf1cca126c73d80610b960f72030c4d30a423a1c585806106b60474072407b95f62c8403b801f14c6279c56f88e706862c5c198801701aa0024591804f15d901de66080c71b2a030c72e802915f637541e780c51a8a046c39985830ace007c58b8331002e3bbc5318f7901aa2c847aa895900123d04591806700f605ac0b389890ad2229440d8239001a3354306804502ca0e1c75780f7054a0abc231848f08fe120425981d11cca39c40df85751cf601dc24082a51646172c5468aa3115a16f420c8a7f12520fbc10d84d080ef01c47628369016a13e42908077111501ee5918b21002e035400f8a63162e0cc40338afb13ce2b7c004804f08ce0b2a03bca2d087501c653189e715be245c02f8069848604f42b181b080cf0c1c00083d107061ada027c0db103622940dd813f035204dc1bd40378242045c066867e8053005c00f8b211646002401484a709522bec40d853508ce0b2a016c077014a013c241802d06be00da016c16d01a601da014c34516462bec16c816d0abe00b458b8b23060e035419880290376139c066881b02420594233846308d621bc28d85d103d100a64b980278fe206a200bce5d1982019c00f802714c6279c7bc8b23164225640048029163e12f45918311011a031c6ca80c3018a0a4c3c482671b5601447588afb0a663bbc6ea80171ce205842c18cd51a8a03dc58585671656107c73281d111fe2cfc73d87970b16043c75c874b0a9202cc07d819e805301a403d8b1f0622176c0b08b170c4e00a43f94069963e2c8c2ed8235086610bc1de8a6313ce02c458b854b0a9e20cc03487f3059205bc1a481e5053e01ac2408a5c80cf06347588cc1018e36540618e5d004e2bec6ea83cf018a00244ac8b23002e335405487330b06159c2598b2100e22c7c02880fb1dde007c7bc84650bb60ef411a84bd0a6610dc738808316563b143ca8067003621a444580b31d9a0602033ceb1018e36540618afb1baa0f3c2b384b30f2a2c8c7aa8f4100ce13e444580f703a1063603880271642256400f8cc100f6298c4f3818d06921fcc58b418d96462c7c188808d077a2b7c53189e708ca176c39884f700d6189c24181c3023a2c5c26787f309fe060c49b857909ce241c2d689450e5d01ee5918b1f13ce3de42ed88330aaa2c5c6a28dd51496243c1a48d5b01da3b1403d41819d7203dc3724155818e36540618afb1baa0f3c2b384b30f2a12fc07b8f6703a202f2038cb21163e0ef40588b1702fe2c8c0048b2100a2152c038886710fd02c658f846516460c442ed80510aee065430b4071963e176c11a842f02aa10cc43783bd08ca014403582db0902262452e80708107298c4f389db122e04f40588518804f2c845918b1f08be01440418655004e0d1458f846502c9020e0418b1e82c30b2c0a5c1e5104103be16580ee81070d14591854108ca020a07fc20f0fc103363d180fe802f2c7c08f816b02ce2c8400b81a700a32c7c188805080f70cec0638d95018a046c3998583019a3bbc6ce8b23163e3ac42ed831108ca14cc25e8991079208041408e7107f6073466a84b3038e18ac3ca82cf06a2222c75c8a751d9a03ec05983e300f503ee25684af1036221a076cb1f046a101403540d3809e034a05ec88b09f101ee7a084f31645017e56f89db122e25bc35540538cce0eac26e401f9642002400f8b23163a04c4029847f0472017a03ccd451982256410b8b1716121f1c6ea841f02fe36aa02fc31d12050166167805e80a72c742bd805306a608a2025c5f503ca0b2c09a82630a4d007e590800900b22c7423f80bd16462c5c025833d1982031c6ca80c51a8a046c39980c31b3a007c31882dd098a36ac6d982670c722564739804d1ef201ec777806b1d5e12cc72e8b2b10d201e43e3841f001e335203dcec5018e031408d873301860b742628d9d1b662c947398b1d15f6003c2998eef1baa33547578b09083e12cc16788b7167e0c241718e67028d01760a7823280b302f45928b2300122c7458b8b210096279c02e896f0076007c02682cb03ca2b743af833d08fe208403d86cf118600d43d380590c1e2494364809314ce187458e847f0822104c11c85ff025e1fe203dcb1d164211fc02e8b2300122c5c00f804b009a3de431a80bd067a33040638d95018a351408d87330186367431882dd098a36ac6d982670c7225647aa8e731e82375458488b711fe3bbc11e858d0f2e19a40358eaf1d7201ec2d38b3f083e003c66a406b88ca0cda02ecb1d0c7233040638d95018a351408d87330186367400f863105ba13147398dab1b66099c5918009017a2c9458b8b2100962bec6ea8b09116e23fc0268f790c6a0cf44ac8533001e3abc66a82cf083e1e5c59f82e31d721524035404d83ca15cc16c8085094e0522025cb21163e119458e833d08fe0cda00fceef1646002458e80bd164a2c8458b801f15be279c026858f00ba012c31c8e731982031c6ca80c51a8a046c0bf8dd5019a1e3c3998583067a2564299800f1d5e335425980f7116e0b3c03c405d9ef201742b982d8809b2c8458e847f067a2c7c23283bd08b9) (q (ReplayFast.packedGroup 6 0x15d40a28e71061a00bc12a8037083a105430e40379d8a016475785db08ca133c10a8656805f0c642fa81350a0a03444f381d8805b2c8c001800902622c8418f881b026a17d416581e5002e0a74014c1fb0146083c12e401790361112002c13110362624433894c8007001401b801f162e0cc453189e7002e2c845918003089a1e9c461804d04b6013c0048b210052012466080c71b2a03141498d45023636743188e5d162e000c00b80851ce22cac591810b003e00dc002802f1d8a1e9c16589e704b6079402680c30f12159c777826712b23d0401a816d02722c440228eaf054a0abc074802d096600f466a886900f20c2473286691cf6148425d8ec51dde36ac7aa8f411d720dbc7668a75168604cc1ca84230036011c7ad82391e9218740c28a45021e3b6476d81df12b6271c6ad813711c212e2027c7f3085a183c49b8a510796163c056803515a213d446a8045033603a418089d90eb206bc2e6844a809315c40e7402f809a0cc44f3891715ba25bc12184410b1201240d788e90795000e00280371cba33040638d950186031401482930f12351408d8d9d0c62159c6d58db3162e007c00b8eef14c6279c1338b211eaa00247a08b231baa01840b08b091ef21fcc73283490aea05140248ec506d2000c0178eaf03a2014c1338dab1b2a33046a2811b1b3a36cc5848e65162e0b9c415804e80a7014c086882309760eec44588cd1616013a029ceef003e00247a08b23198214fc4b6888b0a420eec73d860b1ce2017c075404f8a4239ec3058e7100be08ca024c93714c6279c4ed891715ba25bc1cc82430882162406f81570ac616b434b86af111a26bc39d8987146d001601481eb006e397466080c71b2a030c06282930f12351408d8d9d0c62159c00f8b170662005c7778a6313ce099c6d58b211eaa25640048f4116460f4c3f58f790fe60d2449b80490d9e11343d38175085a230c1e5860f015e0b2c6ad8a510b02235441083eb006a0b0c316810919aa0b040228e7100f23abc07483011cca12cc0e887591cf625b40d78521000a3ae43c88549084629d40ef80a0809b1b3c461858080930f4c029403796460024590801700522bec0308f7900ba397466080c71b2a030c06282930f12351408d8d9d0c62159c1338dab1b6637545848e650aea05147aa8959006e002400f8b21002e00a402e8e5d1982031c6ca80c3018a0a4c3c48d4502363674318856704ce36ac6d98afb1baa2c247328575028a07941658b1714c6279c7a08b2313b6245c56e896f0c6a0e641218441026e058c3f1826315860ac40248a3b009a06c2024cf790092148473d860b1ce208cc19e805e8093330408d8d9d1b662c247778f55046211ec75c8ebb1d5e11942998201037a356c02440379d8a0da4001802f1d5e0744027801b05ce00da027c5211cf6182c7388b3f083e335419e800e805f351458b8cc108ca14cc1008e71166639ec02740039d8a39947778f551e822c8c660823106de051c05a802f1d5e3d9c7b48ecd062211942998201011a3aec7388b33000501860f28345029205b418384a70249017e0078b3280bb2bec591809100a7172c0f282cb07ba12b4257881b088a18340fd80a301fd013e6ca85210b16008c16f805c8053007c53189e70052005c06a8b2100122c8c58b8331009e014c5918009003e2c8400b80d500522c5c198804f02fe05b423382ca80a71fcc02a8349126e212c57380cd0f4606d40a185790ba625044a280450fa21f0c3ea8190809f298c4f380d901b6013c3f98055126e06ec2788143103608e410c85c0809f036c06c8a6313ce2b7c1a2816d0caa019c02740379e822c8c20b80768053018459080091646017c0b58167047215a401b861d00523abc2ed846502ca00ac029863c805333045918f410012007c72e89591642005c06a80291ef201846a2805f15f605ac0b38569006e375466a80f700f63bbc57d8dd5018e3654062811b0e66160c06183cf0ace39942ba814502d6059c11c861d091e11fc03883690cd239c473d848108f215a466a8b771eaa16ac2d28a5312ce025c15282af037e1eec04c81fb0146083c12e8129034a064c5858d5b1ada1484315836f021e29d45a1811880f7031c6ca80c502361ccc2c180c3079e159c7328575028a08e430e848f08fe01c41b48e711cf62c5c777814700f614846ad82df11ca199c3bc84290d4e137202fcafb0012047c01b84670595014e04584030db100de66a8029003e2c5c1988061002e3bbc53189e71ef203545908f5512b239747a08b2319821b4406c80db006e294c02f81bb027a1ddc2738ae710360c1c0298d5b01623b140638d9501862bec6ea83cf018a351408d87330b06159c07b8e650aea051458b8eef097e3d9c269812d1cf6182c73883af0a66108c1858eaf17260552058c07b1d5e176c23284cf011a219c398405f80c22c8c0148b2101b2036c52986d119aa007c58b8331002e3bbc53189e71ef203544ac8e5d1982158c0d4897312260f84132844f0d8e356c2bc805f00f63abc4c78993146d023628f85db0886060a029c8e500a501ee57d8dd5018e36540628d4502361ccc2c180c3079e159c07b8e650aea05141b48ec5162e3d547a08b2303a2051c096860b075e108c185882b172601de2f580bc80bf276c02f859280c333040638d95018639740148afb1baa) (ReplayFast.packedGroup 6 0x2b1458b879d11961244015800700b201f4739883516420cf412686391cba3abc6ea8cc1018e1dc466a80a90c6e03842c1878f165621a401d86d1008900ee58f8eaf012e14fc0c78b1f164a2b1405e800713a2273c465879d13ce1a8403286610dfa192436488c70af214440378ad100762714362867d144a214c4a84065963e001c12680970a7e1dc466a86a1164a2b143ce88cb092201f473988351dde18e472e865912b23abc66081a916460194482887513663b144458a7505d23d040588a451d9a0c0c46b80631a89019658f8b25158a124459180970a7e001c126877119aa1a843ce88cb00fa39cc41a8eef13a2273c31c8e5d0cb225647578cc11a8a01940318ec511ae222c1818a751d9a0ba45228f41016101f6590833d049a279c198886d0ac606a40048555122615e41df86c706b20dd44c286d106fe032a02cc0a3163e2c945628835017a00ac58b800716420cf477789d1049a273c31c8e5d0f3a19645328eaf1baa330406384270d96210c76280970b86227c0568771008a14fc05385f915a22c8c1e88cd501b6206c1f280a9114e18dc070895d0b0635642b381990752038c0e8888b14ea0ba402c8e7311ae0c0c7668a451e8202c202cc667098e1c7c3704007964a1244465879d163e2b144f386a106f219343248973017a062c58086b5018a06bc2d689c1139205ec2ee8615009e2cc4148800680572c5c58e83310cce028c592849111961e7458f802b021a045440387610ede089c26e8a51149e034c4e780d5052100ae6ea80a3163e2c945628b1709222c741988973106a330406385fd01c2397431b85830ace351459180bd1dde00d47628667164239c4465879d13ce29943508eaf00b2273c12680af10da158c0d4808900120004489848f0af23d0417983bf0d8e261476d83a90cd200ac36880b50e2e1c4402283d511d6111432888f30d3e21ea015c555163e39746ea8cc1018e18dc2c18b2b1b56232c35080970d921be41ac87cb06d623ac1a384c7076e0eb403e80c907aa114411c8297022200ac26a40c99e823bbc7578b1f1baa33041f586bf1666206c1358111019213542518f5480b32c7c58e833112e61e744f3818b0d6a0de406285790c9a1b2c0d7805510da02244e089c915e2016438b800710f5035644b8a1b0d15034e35080d301121c5c38586f481a71b2c42185be815f2c7c4e8824d139e2c945628491163a0cc44b980bd0cce1e7453286cb1086025c2e1889f03fe029c2fc8ad1035e0f940c480af121a131c34c83d105e61c841a48805008a29dc38f40d19d5e2c7c5228205019b39c41be8b1c8143222c53a8eaf163e006c5a1830308563b340488a4504e222e405082488037006c17380c881630ffc215809104e202c412440c98a7e17ac44587bb14ea02445a180c2818b062c5c7409585fa29d45a1842b012209c4124809901421f4c04a88b88187026423040bd964a279c57a8ad70c8902d659086cd0da21874247847f011102c604c80a107c63d5445c40ad81622c82032cb1f012e0c4c465879d14ca1a842bc81af0d921aa4032869f0c92115444a89dd10f60f940f0885f0eba214c43a88590a0606a40bd8a468157178c5e0865281472c8458b80ad07a6028c36586cd0da21874247847f011212440b48b22814707f405583d30be22c7c591866b003a02cc12680b1163e007405989d1049a273c2488ac511961e7453286a1163a199c19880a3015e02d43b0876f044e218452781771126122450640b5963a0cc404b81af03fe022422c80d901b608ea057cb1d0312243434c80af16f102ce58f8ac511961e7453286a1146e014c2a9818b0e7e1cf42bc87610ede089c5288a4f09ea1124506817902ee282412340b1867a281a057c34909ed022658e8089035102b6591849f164102262b1832c80c702246d580a901c6018c6ea80331ab1028e5048aa5155624dc520409791961602046ce5d00f100861038ecd05fa29d45a18099011a09c404b8f6d06fa22e200ac1050041004600880150b8102867b984c081333dc426040979ef20e72048cf79056502367bc8670811712cc18440858b6e1e5203dc1d30c5d01e623985c480ef11cc75d40718a423aea02dc05b164101ae0768b208013140c004406780d62c8201dc03b1649018616e83fa80bf158c07a40238046027a02ec8371106233a01ac427163a158c01a405b863e0322014c13103ca0c7c40d802880a32c7c09885db00a2219c076400d964203640064035963a20644888427006901661f289cf0a49014e3248854809f2024406863a809b25dc28b404b859623ac4f18866805318342fa8135059600a422240479ab6011a01ec6a70079012676284bd1115008e01182df029d011e6ea826f1a8900860898837004100f634d873910e100b658f850b005900de1698989052d00d629d81a8805f279c121402d82b21ad2010c77911ca0a8a00fc6d10d9e220200cc4bd0a91001600c80210ff22db40cb400380062c940f88004801306a42b18264800b000c5928b23164213642f84003962e2c8c0018009003e2c8424f831f005a00d40d98afb1dde3de409883e312b239747a08cc1018e365406180c502fe1e9c0ba8dab0526016c0b08267026a17d402582cb03ca1e2466a84c90fc6094c5858d9d0c86028c3188db30f8e069c00285671cca23e42b08b930b2e))) (q (q (ReplayFast.packedGroup 6 0x335400d8959015218dc2c18b2b09620bac0308b2509220ef458e8331005e199c00388cb0f3a196477784bd1d8a0b2c1a489370ac613dc2d6802115ea2bc45128d451746089c03188d7010a19a40268b2105960c7c02d87ff1312229c28a8999103a04840b8404d9eaa013407c83a7097501363dd809104e2092404c8b4314ea0124142814b12d900de0878070806b2c840028b1708362c840028533163a0cc41de8465000e124401780371645006e5908b23003605a2018c09b1645006e58b8b190922001400d85330069006e6ea8cc1018e050431b85831cba2c6458b86591ab2351419d80e3038203842b38005097a3b143ce8a651b562c84777853308ca0ef458e8e7111ae0214100800719aa097c4ac80ab066200c403c804914ea1eb4591831102d2124401780371e8202c45228ecd040e01dc758810f003625b42ed8f550ffe077201bc1fd14a60e02017cb21036e036432f808880432c840028533163a00ec23288cb0f3a299430c8a4114922c8c0338543126e15541888169091e024c1ba849100da1b742d686950cce18840a8401d884e1c6a007c04d1649001e590834714f500165918005005e2c84592833d0932036406d8a530b0d00160178b17003a279c58f802100a609ec0f9800716422c5c0178b19164635144ac896f158a0cf46ea800f1e82001448b80071632008458f896f1642279c56e8b1700a600bc13d884103e62c8c21382cb13b60cc42b1875b055600dc014824d130a091405689af082616d2002ceef163e18d47578cc11ab6132406380e10c6e160c72e8567163236ac66a829b03a2063c334863916421a84739822d11ae0c0c2a48a75016229143a585a7013e19b40e684ab000a104c0564053800e2c645918017164100be590802f164605a2017cb1f00422c840038b1900a62c8c004c9e704f6210458e88430ac625bc56e891714c6010c4ed8441001201d40d7802f0051014e5908b23002d00865908021162e014c19e801d164a0f4c24c80d901b62c8c17b8a530fbd014e0298b21164605a200ec6fb11962c7c3508ac500ba007441a8975156a25cc2d6805901590076590847f067a2c7c1e9801d015a1bc423a80c480a72c740108b170df62c7c56280531642001c58c8b23002d014e41a833112e5008659080210077279c0b48b228043001c58c82cb16422c7c3508b17119601bc5928ac500420cf423f803b12ea2ad44bb8275015a1bc423a805306f225cc50488a100f900ee0038b1905962c84010833d0076093402280ad01b2036c1e88989034e229c14f812f04261f8a01dcec51d5e375466080071ab6132406380e10c6e160c58b8b1f163239742b389591b562c84010833d001e335414d81d101163bbc0378f410cd22c8c31c8b25158a1a840c5803b00de2c5c01081e5006d00ee739822d11ae053c1818ecd05fa29d405887fd0e8a169c6a2809e806f001c58c8b21163e2c8c0148a6311961a841bc864901262c94478847f067a2b1401b810302020004489805500761d840ae886115260a0a01dc18b164215e406289a30de20f54222403785962084591833d164a2b14504889f0bf2001416a82ed06e60dc4231846b0a9628bc03287e280432c7c0038b19162e01bc58e8f411646330406384c909620bac31b8dd50b0601847388b251b563b147778b211d5e25641988e5d004200dc66a8095053625d44bb897f12e60b3c46b8a0904ea00a476d808b0eb23d5401d409580422c5c58f8e5d163a0cc44ac8007163201bc7a08b2314c633040638d5b099212c417586371baa160c0308e71164a2b141658dab1d8a3bbc5908eaf19aa0a6c16788d7011619a40f28821005235147aa8095141221044218913126e01543638a93130a283c5028edb02be028204acec51d5e330406384c909620bac31b858300c2022c33480bd164a36ac58f85b1113e2bc42fc800516160c0c76682fd012a29d441380b1013e00b201bcb2101ae0fac02283d107aa23ac2224021962e2c7c465800716321a841bc809300422c8406b83eb07a20f5401b89890642229a010cb1f000e2c645908b17119601bc58e86a106f235143268e5d12b23d045918cc1018e356c26484b105d618dc6ea858300c239c46d58ec51dde3abc66a829b059e235c045866900523d5404b810d104612ec04f87bb0041025e7a08b23163e14fc050407d83ca181419a406f800e2c6459080171645008625d8020802f17c40fe83d3115a12bc2568017103607ec110860c80cb095c09b80a7065e1bfc0d4405988ea014a01dc669014100b6068810d019900ae7388122800f2c7c0518b25162e1244015800712ea2ad44b98b210b5a11fc19e882d00a5001e5328b170f3a001c05580a3164a2c7c02e802b005a093402c402d963e028c58b88cb000e1d845928a650f3a02ac165803b158a02f459181c3020e00ac24889e70d420de458088f1012619240d4817b1642177430a8325067a0dc41d282ed0922232c58f86a106f219240d48b21067a00040498ac50d6a11fc1a7809d005a1b4405a8a6707aa137a016c8cb13ce2c7c35086f501661cfc39e802d05c10166590833d02ca02b406c83d113120b2c06d881b114e04bc14f82130fc500ee5928ac50d421b2c42185c3113e0bec0f286ac800f00ac58b80a3000e0934590833d00762ad423f845c80772c7c35080a3164a) (ReplayFast.packedGroup 6 0x33c289400389b62c5c58e8b21019e00241c5800280130d24012400383ca2c8400183d30be22c8c23687b5000e198c009823a800700ac0138b210076136c58b8d4503c60c542778b19163a033c592800903da1fec6ea846d0456160c0b283fb068e000c247861d07aa123c01d8b25163a2c643fd8dd51dde2c5c3ce8a6d14822bd452385551cba177430a8ec50cce23cc4ec862d10f6193c24481c90016335405282cd0e1a1ca41258355030e06bc392869e80173d0475783a90cd22c5c6a281e3062a13bc2c18b231ce22c7400c8023002e235c7aa8a750ffe02c45228ecd06060ec44b68ad50bae0102001cb1d09b62c645908a6d162e1e7401d81ed164a009c3fd8eef14822bd42ee8615001200ac762866711e618b4001839f19a9000e26d8b19162e1e7458e8f41164a2c8401d822b1a8a078c18a84ef0ff637542c183fb1d5e0ea43348e5d164636ac73880cf0006006405c88d701423d5400e82d105f100265928ec5164200ec26d8b171a8a078c18a8d5909de2c6458e8a6d1ce2002c3ce8659019e11a41de84bd010217b466a866711e621dc15082dd07f600a40088a47003e17745918f4115ea39742aa8eef10c605946ea82a9000e2cac24083430032002446b8669005a04ec0068285009229d41a5809104e2092404c8b4301ce3d52016c2b7041100ae58f8b21077a01cc59140299642033c1de82ee804f136c35c8b18804b16140b240239d5e2c5c58e8e5d1ce235140f183151ab213bc2c18b2b1b5621dc00c826b002e022c53a82bd16860e82010c039076e0daa00fc0f30ff5007658e8b1914e210fc501832680372c5c6a280dc803336ac00181ca802f3abc0e888d71d5e2c7c44582fd08ee14fa007cb190f3a2994055400d8c9e07140df40038176356458c8b171a8a196443b826880032c8c00080031639002673888b700110006591800100070014012400180022c6416581e5000a05b45908b2300061504085803301de0a7c1d1821d0446129c2bf4001800600040028b21068a0ef4232800d000e003c59185410caa246c1128616801f00140008b210cce20ec368834500ce123c2328a710d422c5c4658b230a820c4400c893f14ae0d643db86210dba15e2000c00303ca005c5928b170922232c0028b21068a2c8c2a08b1f13ce1efc3ce833112e6003c5138af10036042c44082270001006e58f8017164a2b1458b8491066225cc05e879d1196001459083450d4229c4055801b02e600040b280450956034c00e401b962e29c43ce80ab163e005c5928ac509220cc44b980bd000a2c841a286a11646006c0b281a3008a00742554001964a124458f897311962b1435086d11036031400080af035100765a2818b009d003e198879d0cce29c45928ac50d42232c002800f0b62191402f8089035207cc5278a5113b2244c1df848909ea23cc00f835880370cc44658005068a2c9456286a10da2036c06c80c50caa02bc0138124803300141a2800d1076036c00c8004802b3abc0158ecd0029006618886550249002e25a800a802f2c8459180050fd50056757802c800b00140014011921226840184005964200140198b190f7e05a459140099ce2021472e88d6800b0014590800908ca0802004c0050a6600540048b1d0f0e2c640028b230022249c590805100862c7459289e7124e04f4041838d086e20d42ef823480230014299800516460c4459083c708ca001c00a8009163a276c00b801108ca0f1c58e891713b6005c5318ae513ce109c00d80188023004400e81b7017e17dc2dc8a5312e2080c203826c803b2c7448b8a6300862b94281801980d22c7200bc1ef007a10dc13640118b920f1c0a6887d0a02004200ac005164211941008009162e1bec59080050a662c741988017003a3ac401d8b23164a132c1c58e5d1982031c66a8959015212c41758e71077a12f476284651dde37547a08d4500f6160c03080290bb63d5400a825907ee0fe41d481cd086e19a4023803d11ae07442508018803b2c9456289731069005656f8a630cce1de447280151026137200bcb21000a14cc58e8b1700120e2c00b8b2280370c7c0d04019860600647668a7501622d0c52287c5119a024456180c2801300142998b21000a0ef40178b2513ce2c5c58e8a6300460d2401089db1642267402b891700ea2de4475801b16460024002801d06222b7423282cb006a23ac1888465059604d415386290096102c0b384a3024e1f6c31281b90b3606ac266803e806b091412181b1030e04dc34d86a90e72226435e843707f1008e017801b16422c8c0108b250012008c002401d89220072011c5db00d500867a08eef000a33046ea8b210a662c740108d5b1ce2031c26486370b06397459584650402335400d8959005e2c5c6d5829b11ae3514011804914ea12f476280c100c202141748b230596079441080291eaa00d2011cdab050a008c04640359b5633040588b43148a1f14766809104e2092404c8f671ed2147450f8a21029e25b404f8036805f2c8400d8017164500860028035164a2c5c2658491164214cc58e8a63077a00ec232801b05960cc40178b2300420c9402688eb0686219c4c4812f053e084c3f1404d963a0cc4465879d14c613dc5798a5706ea022436e80f10d2a0542010ce5d006a2c5c7a08b23164200142998e711baa330406384650402)) (q (ReplayFast.packedGroup 4 0x592001c0031baa00446ca8005129e3354325802b1cba021c26182930b06159c7a08b23004a099c6d58a6500520064010801f16423bbc067846d0a26059458e8e7106922c5c33380fd0016008c35c800f1d8a0034757801707522cfc15e8a75002a0072012c79d162d0046590800508da00a40168299019e00bc00882ad0ef229940128847053a0ddc168833d064e2c72017c011005200b414c8005164227fc5328847087100460088004805b001c590400b82a6041c005402b9b56087a014cb2307e20012012c00513fe2c82007c00f1641007600e8024804f033c590402581622c8a001c003000100260048b248037006c592401980322c92011c52b164900865788b24803f2bd45924009803e2bec3d38001049e008400489a08043000458e824f0a25007e0f68000803b001c590401b93ce0db200ccafb1749004e5908007962e00643d38b230002033c009815b163a002423683d3003207c42e58a6914c6290457d80070c3a08fc0be84190e090066000815b07a6000423686e912762c6458e86671646033c0f8833305a200641dc80a70be21c14003823a8033123c30e401380020f4c4dc40119642033c2368556801f11b404785db0c3e0c4403f8693004213b2006cd5900362c62005cb190a7e205c095400389b62c5c0078b210006) (ReplayFast.packedGroup 2 0x40028b1903da000a002cb21000200140f280cf12bd00160028007164100160048b168007004c00281e50005001615680048007000c0048b168007001400182cb004e0be2001c00305a2001405b829c80070094001801b16420d2400280cf08da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8900400100000000000a0000000040000000080200008a0100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8900400100000000000a0000000040000000080200008a0100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8900400100000000000a0000000040000000080200008a0100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 55, 59, 77, 87, 122, 157, 159, 204, 218, 228, 231, 235] 0x8900400100000000000a0000000040000000080200008a0100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
