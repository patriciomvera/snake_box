import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x173ee02a0)) (leaf 0x1101b9)) (.fork (leaf 0xfa1742d81d) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19a2344580d) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1bc35867) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ce1bc33863) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1722644a889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21dc39867) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1e22c456831) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x18ff1862e)) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe619431843) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16625449883) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e234466891)) (.fork (leaf 0xee1cc31853) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3545a875)) (.fork (leaf 0x17e2c45788f) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d633c6584b)) (.fork (leaf 0x1d61b43582b) (leaf 0xc658523e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021fc3d877) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x19222424809)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 55 7 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1548f8)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x10915f) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19e27c4780f) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021c437869) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1da2f4588ad) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21a433829) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d638c6586b)) (.fork (leaf 0x14227c4d81f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1021e43a869) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xea15429815) (leaf 0x6604c)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1c632c61883)) (.fork (leaf 0xea1a432845) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee39c718a7)) (.fork (leaf 0x16e2644b893) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1b635c69853)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1822c4578ad) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ba3344684d)) (.fork (leaf 0xfa1b435865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1c23746d8d5)) (.fork (leaf 0x18628c41803) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x15a29416825)) (.fork (leaf 0x1722dc5a899) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1528f4)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xc217c2d81f) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x116a2b)) (.fork (leaf 0x19e2444788b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be33c4784f)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1e634c59873)) (.fork (leaf 0x1722a452889) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a232463889)) (.fork (leaf 0x1ce19c23827) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17627c4d88b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x7)) (.fork (leaf 0x1e62d4598a3) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x63e)) (leaf 0x118a2f)) (.fork (leaf 0xd219431845) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1aa2644a893) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61cc31833) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1da374688cd)) (.fork (leaf 0x1d61ac3182b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23bc758af)) (.fork (leaf 0x1c629c51883) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ba36c6585b)) (.fork (leaf 0x2022043c841) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x13e25c0f817)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 57 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(finish h)⟩,(conC h 11 (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x15687c)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1d639c71863)) (.fork (leaf 0x14224446889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c234467891)) (.fork (leaf 0xee1d439833) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d21e434865) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13e25c4781f) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2e45a835) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ca31461845)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba3646a895)) (.fork (leaf 0x1ea1d439865) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023e4748d9)) (.fork (leaf 0x1622bc48831) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be344678cb)) (.fork (leaf 0xfa1b43284d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe3bc678af)) (.fork (leaf 0x16e2bc548a7) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x13623445883) (leaf 0x105603262))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722dc4c839) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x176ee65ca)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xfa1742a81d) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1be35c6789f)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x124818))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1622a453889) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1d239c72869)) (.fork (leaf 0x1b22e44c889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xee1cc33837) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023c460881)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2b9)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xd619c31823) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x16626c49883) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61ec39863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1de2fc578a7) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1da3346584d)) (.fork (leaf 0x1d61bc3582b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14227c48821) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f23646a899)) (.fork (leaf 0x1021fc3785f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2dc53837) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(start h 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1558fa)) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x1021842f851) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e6394718a3)) (.fork (leaf 0x12223c46889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233c66851)) (.fork (leaf 0x1021c434851) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1da2f45688d) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x19e3346588b)) (.fork (leaf 0xe21a432829) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1be27c4d88f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1ec3986b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2cc52835) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ca1b432825) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1de39c638a7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1d439855) (leaf 0x129822))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1822c4578a9) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1b43582d) (leaf 0x122814))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15226444809) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xee19c1b827)) (.fork (leaf 0x1822e45b899) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1538f6)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xfe17c2d81f) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1d639c728e3)) (.fork (leaf 0x15e27c4788b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x12589a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1d22e454889) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b232462889)) (.fork (leaf 0xd219c32849) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1de3b47586b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021e43b875) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb215429815) (leaf 0x5602c)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x18e31461883)) (.fork (leaf 0xca18c22825) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e635469893)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1da3446684d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b634c6585b)) (.fork (leaf 0x14622c41803) (leaf 0x1308b0))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(pinD h 58 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x15787e)) (leaf 0x1822fc5789f)) (.fork (leaf 0xce19431823) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1a228448889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1a233c48851)) (.fork (leaf 0xea1cc29833) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xc4581300))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1be27c4781f) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f23646b8c9)) (.fork (leaf 0x104a07) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x18620c21803)) (.fork (leaf 0x17a2d452835) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11a804))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1422644b889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1b235462855)) (.fork (leaf 0xfa1d42a835) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1822c456891) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be3446784f)) (.fork (leaf 0xfa1b42682d) (leaf 0x123816))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x106e06262))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722d454839) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1518f2)) (leaf 0x17e2f45d89b)) (.fork (leaf 0xba1542681d) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be36c6789f)) (.fork (leaf 0x19a2b44680d) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be33c6588f)) (.fork (leaf 0xde1ac3382f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x10d1a7) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ae33c638c3)) (.fork (leaf 0xee1bc33847) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1d239c728c9)) (.fork (leaf 0x1722844c889) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1dc39867) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023fc60881)) (.fork (leaf 0x16e2d4598a3) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x2b5)) (leaf 0x17e2ec5783f)) (.fork (leaf 0xe61ac33863) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ea3a472865)) (.fork (leaf 0x16625c49883) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x10e1d1)) (.fork (leaf 0x1e61dc39853) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1181f5)) (.fork (leaf 0x1622bc4782f) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d61ec3786b) (leaf 0xc758723e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xba1340e80d)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 56 1 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(start h 2 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x181efc2a8)) (leaf 0x17a2ec5683d)) (.fork (leaf 0x10c15f) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d6394718a3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021c436869) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1da2c45688d) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1b633c668cb)) (.fork (leaf 0xf21a433829) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1be27c4d897) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021e434839) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x79072)) (.fork (leaf 0x16a2cc52895) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd219422825) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ce38c638a7)) (.fork (leaf 0x16e27c4c897) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e635c69893)) (.fork (leaf 0xf21d439835) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xda1ac3282d) (leaf 0xced96242))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15224444809) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x7e0dc17827)) (.fork (leaf 0x1722dc5a839) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17aeee2a4)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xbe16c2781f) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x2023846e8d1)) (.fork (leaf 0x19e27c4888f) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1de1bc3382f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1722c454889) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1d232463889)) (.fork (leaf 0xe21a433865) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1d239c64869)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee3646b897)) (.fork (leaf 0x106a0b) (leaf 0x12c828))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x4e01c)) (.fork (leaf 0x1762dc598a3) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x202304588a1)) (.fork (leaf 0xda19431825) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239c718a7)) (.fork (leaf 0x16a25449815) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b635469893)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d61ec3582b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1e23bc738af)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be36c6585b)) (.fork (leaf 0x20220438841) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 57 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1887092ac)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe619c32863) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e639c718a3)) (.fork (leaf 0x1a224446889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e234467891)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d63346588b)) (.fork (leaf 0x1d21a432829) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1be27c4b81f) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c23646b899)) (.fork (leaf 0xf61cc3585b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12620c09803)) (.fork (leaf 0x17a2d452895) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ca334648c5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xf21d432835) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc214426811) (leaf 0x10ea1b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a233c6384f)) (.fork (leaf 0xda1942682d) (leaf 0xd259d338))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19623c45883) (leaf 0x105e04406))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822e45a899) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 61 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1776e75cc)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xfa1742681d) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13e2444788b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1de33c6384f)) (.fork (leaf 0xde1ac2782f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1d22a453889) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ce35c63847)) (.fork (leaf 0x1ce1dc33847) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23a473869)) (.fork (leaf 0x17627c4d893) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1dc33837) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x5)) (.fork (leaf 0x1762d459893) (leaf 0x155ea4290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x2bd)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xe61ac31843) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1ea39462865)) (.fork (leaf 0x1a62cc49883) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61ec39833) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x15e29c4782f) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1da344668c5)) (.fork (leaf 0x1d61ec35863) (leaf 0x120810))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1e23bc758e7)) (.fork (leaf 0x14e29451883) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1be3746d85b)) (.fork (leaf 0x2022043f871) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xba1540e815)) (.fork (leaf 0x16e29c4b837) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 56 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(start h 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1857032aa)) (leaf 0x1161bd)) (.fork (leaf 0x1021842e851) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1d639c718c3)) (.fork (leaf 0x16224447889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e2344678c9)) (.fork (leaf 0xf61dc3a873) (leaf 0x12689c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1da2f45682d) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b6334658c3)) (.fork (leaf 0xf21a432849) (leaf 0x11e80c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2e45a895) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ca334628c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1de39c53867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xea1cc32855) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1622bc54831) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21b43284d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x101147) (leaf 0x1de39c6786f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1922a444809) (leaf 0x131832))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722dc54839) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 60 7 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17e6f52a6)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfe17c2781f) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ce394718c3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x10a16f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d234464889)) (.fork (leaf 0x1d21a433865) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14227c4d897) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1021e43b859) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x5b036)) (.fork (leaf 0x1e62dc598a3) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a631c61883)) (.fork (leaf 0xda1a432845) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de39c718c7)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x19a3144684d)) (.fork (leaf 0xe21b43584d) (leaf 0x121892))) (.fork (.fork (leaf 0x102145) (leaf 0x1de3ac738af)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1b632c4d85b)) (.fork (leaf 0x14624c41803) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x7a0d416825)) (.fork (leaf 0x1822e45b8b5) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 58 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x18bf102ae)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xd619431843) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1da39471865)) (.fork (leaf 0x340580a012223846010) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e2344668c9)) (.fork (leaf 0xf61dc39863) (leaf 0x12781e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d61ec3686b) (leaf 0x11f80e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1f23646b899)) (.fork (leaf 0x1021f43d83d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1322240c809)) (.fork (leaf 0x1ea2f45a835) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ce324638c3)) (.fork (leaf 0xde1a433827) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b22644b889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3646a855)) (.fork (leaf 0x1ea1d432855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023f4768dd)) (.fork (leaf 0x1e22c456891) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de3446784f)) (.fork (leaf 0xe21bc3584f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19a2444688b) (leaf 0x10760740c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xba15426845)) (.fork (leaf 0x1722d44c839) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x151872)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x1ba1742d81d) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19a2b44888d) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x19e32c6384f)) (.fork (leaf 0xde1ac3384f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce19c31827) (leaf 0xb6565234))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b22644a889) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21dc39837) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xb615429813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2b3)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe619431823) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1da3a472865)) (.fork (leaf 0x13625c49883) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xee1cc29833) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x17e2c45782f) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d636c658c3)) (.fork (leaf 0x1d61bc35863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1c23646a899)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e2cc53897) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 56 0 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(start h 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1816fb2a8)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x10aa13) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1d6394718c3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021c437851) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x17a2c45682d) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x19e334658c3)) (.fork (leaf 0xf21a433849) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13e26c4b88f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021e434859) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x6a054)) (.fork (leaf 0x1e62ec59893) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1c634c61883)) (.fork (leaf 0xea1a432825) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ae2644b893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21d439865) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622bc56891) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1da3344684d)) (.fork (leaf 0xda1ac3284d) (leaf 0xce595242))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16a2b4548a5) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13224444809) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xea1941a825)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17a6ed2a4)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xfe17c2d84f) (leaf 0x20238440861))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x2023846e8d9)) (.fork (leaf 0x15e27c4888f) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xde19c2782f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1d22a452889) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b232463889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xba56d236))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23a473869)) (.fork (leaf 0x1b627c4d88b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235c63897)) (.fork (leaf 0x105177) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x101153) (leaf 0x87)) (.fork (leaf 0x1e62d459893) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2023045e8b9)) (.fork (leaf 0xda19431845) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d239c718c7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61cc29833) (leaf 0x128820))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba3446688d)) (.fork (leaf 0x1d61ec3584b) (leaf 0xca58d240))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1c62cc51883) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x20220438861) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 57 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1568fc)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xd619c32863) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e639c718c3)) (.fork (leaf 0x16224446889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c234467851)) (.fork (leaf 0xf61d439863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b63346588b)) (.fork (leaf 0x1d21a432849) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e23b4758cd)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfe1ec3585b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11620c05803)) (.fork (leaf 0x1ea2e45a835) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1aa334648c5)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba3646a855)) (.fork (leaf 0xea1cc2a835) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822c4568a9) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a233c6388f)) (.fork (leaf 0xfa1b43282d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba3546685d)) (.fork (leaf 0x13623c45883) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x720dc1a833)) (.fork (leaf 0x1822e45a8a9) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1776e72a2)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1be35c6785f)) (.fork (leaf 0x10f18d) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1be33c6384f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x124898))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1722a453889) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ce1bc33847) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x20238460881)) (.fork (leaf 0x1762d4598a3) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2bb)) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe619c31823) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea3b472865)) (.fork (leaf 0x1a626c49883) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61ec39853) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17e2bc5382f) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19a32c4684d)) (.fork (leaf 0xf61ac3182b) (leaf 0xc8589310))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da3345686d)) (.fork (leaf 0x1c22844f821) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1b23544c859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x7a0d40e815)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 56 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(start h 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x184f022aa)) (leaf 0x10f1bd)) (.fork (leaf 0x1021842f821) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e63ac738e3)) (.fork (leaf 0x14224447889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c2344678c9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17a2b44682d) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19e3346584b)) (.fork (leaf 0x1d21c434865) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13e26c4781f) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15d6b3564)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ca19422825) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1de39c63867)) (.fork (leaf 0x16e27c4b893) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1d439835) (leaf 0x1298a2))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xda1ac2682d) (leaf 0x122894))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1de39c678af)) (.fork (leaf 0x15e2a4538a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19226444809) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x620bc1682b)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 60 6 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17def42a6)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1be17c2d81f) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1e639c728e3)) (.fork (leaf 0x19e27c4788b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x10616f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b234464889)) (.fork (leaf 0xd219c32829) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1021e43b869) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x5702e)) (.fork (leaf 0x1762dc59833) (leaf 0x1596ab292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19631c61883)) (.fork (leaf 0x1ca19431845) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d239c53867)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b635c698c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1a23344684d)) (.fork (leaf 0xe21b435865) (leaf 0x121812))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x18622c41803) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x14227c1081f)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 58 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1578fe)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe61ac32863) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1a22c448889) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c2344668c9)) (.fork (leaf 0x1e61d439853) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d61b435863) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1b235c64859)) (.fork (leaf 0x1021f43d86d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12222408809)) (.fork (leaf 0x17a2d44a835) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1aa33462845)) (.fork (leaf 0xee1bc34867) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1722644b889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ea3646a895)) (.fork (leaf 0xea1942a835) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1822c456831) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de3446788f)) (.fork (leaf 0xe21bc35867) (leaf 0x123896))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1c237c6789f)) (.fork (leaf 0x15a2444688b) (leaf 0x107607262))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x20230440841)) (.fork (leaf 0x1f22e45a899) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x176ee62a2)) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1ba1742a84d) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1be33c6584f)) (.fork (leaf 0x1de1bc35867) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x15229c52889) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ce33c638c3)) (.fork (leaf 0xee1bc33827) (leaf 0x11b806))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b22844c889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1dc39837) (leaf 0x12b826))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023e460881)) (.fork (leaf 0x16e2d459893) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x2b7)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd619c31843) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1d239452865)) (.fork (leaf 0x1a625c49883) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf61cc31833) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17e2bc5388f) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba3346584d)) (.fork (leaf 0x1d61bc3584b) (leaf 0xc758730c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4c821) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1b235464859)) (.fork (leaf 0x1021fc3b85f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2dc53897) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(start h 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x15587a)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1021842f859) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e6394718c3)) (.fork (leaf 0x11018f) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c66891)) (.fork (leaf 0x1021c436851) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1da2f4568a5) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21a432849) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13e26c4b81f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2102202402803004)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x19a324628c3)) (.fork (leaf 0xda19422825) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e635c69853)) (.fork (leaf 0xfa1d439865) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1622bc56831) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1b43584d) (leaf 0xcf597242))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x19224444809) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xde19c17827)) (.fork (leaf 0x1822e45b8a9) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x153876)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1be17c2d84f) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x12581a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1d22c454889) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1a232462889)) (.fork (leaf 0xf21a433865) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1d239c54869)) (.fork (leaf 0x1b62ec4d893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be35c69897)) (.fork (leaf 0x10c177) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb215429845) (leaf 0x4f01e)) (.fork (leaf 0x1762dc59893) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xea19431845) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d239c71867)) (.fork (leaf 0x1aa25449815) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e6354698c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1da3446688d)) (.fork (leaf 0x1d61ac2582b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1e23bc678af)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1be36c4d85b)) (.fork (leaf 0x12622c41803) (leaf 0x130830))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x188f0a2ac)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xce19431843) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1e63ac718c3)) (.fork (leaf 0x16228448889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e234467851)) (.fork (leaf 0xea1cc31853) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b633c658c3)) (.fork (leaf 0xde1b43584b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1c23646b859)) (.fork (leaf 0x102a03) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x14620c11803)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ca354648c5)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13225c4a889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1b235462895)) (.fork (leaf 0xfa1d432835) (leaf 0x12a824))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x110a1f)) (.fork (leaf 0x1622b454831) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be3446788f)) (.fork (leaf 0x1da1b43284d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19626c45883) (leaf 0x106605262))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xee1cc1b833)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x152874)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xc217c2d84f) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1be35c4f85f)) (.fork (leaf 0x15e2444788b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1de37c6784f)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1e638c59873)) (.fork (leaf 0x1622a452889) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1dc33827) (leaf 0xb956b236))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b627c4d893) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be3646b897)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x85)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2bf)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe61ac31823) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ae35469853)) (.fork (leaf 0x1e61cc31853) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1a23346284d)) (.fork (leaf 0x1d61ac3184b) (leaf 0x120890))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16629c51883) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ba36c6985b)) (.fork (leaf 0x2022043c871) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(start h 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x185703604)) (leaf 0x1171bd)) (.fork (leaf 0x1021842c851) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1d639c718a3)) (.fork (leaf 0x1a224447889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1a233c64851)) (.fork (leaf 0xee1d439853) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1da2b44682d) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d6334658c3)) (.fork (leaf 0xf21a432829) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ca354628c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xea1cc32835) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1822c457831) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21b43282d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x104147) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1c23746a8cd)) (.fork (leaf 0x11e23445883) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1622b41882d)) (.fork (leaf 0x1f22e45b899) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(prev h 60 7 (by decide))⟩,(bitC h 29 1 5 (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x154878)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021c43786d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1622b45288d) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d236464889)) (.fork (leaf 0xe21a433849) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1be2844f89b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021e43b839) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x5d03a)) (.fork (leaf 0x1e62dc59893) (leaf 0x159eac556)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1a632c61883)) (.fork (leaf 0xda1a432825) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee39c718c7)) (.fork (leaf 0x115195) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b635c69893)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1622bc568a9) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1da3746684d)) (.fork (leaf 0xe21b43582d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x103145) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x18624c41803) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xda19416825)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x18c7112ae)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xd619431823) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ca38c52865)) (.fork (leaf 0x12e25449883) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1c234466891)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12789e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1622bc5388f) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d61b43584b) (leaf 0x11f88e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1f23646b859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x15222414809)) (.fork (leaf 0x1ea2d452835) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ce1dc34867) (leaf 0xb5563234))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1422644a889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ea1d432835) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb615429843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622b448831) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1a233c4784f)) (.fork (leaf 0xe21bc3582f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19a2b44688b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xda19426845)) (.fork (leaf 0x3703e0600b91682a04c038) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 92 [90, 96, 84, 76, 124, 28] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29e4b2835080330064053435192c6072a1a7c923124a2ec213cc88d04f10d363998b98869711cc6008474868f2e940fd834686932454629891286170c2c5d143478ade15721a2cac106872b941a0c8a7154d0cfe3cc8ba4867b07ac2d340a1814219d45ce40a5973a19d40524097812e196c5d1430186260c0212dcb990c061d8c39d4169973a05a412d433b97361be43a8433983b21b7436a43379112266a19ac9a318a22682199c1c917350cc63f9832c865f28cc51a81ca865b249c49081ce8653230456d8912864b2d5c5d243238b162da45ce430793560c1a188c38b071a071a185c18f130a0c1e4d781ce86030c2c0e342ff8df228d436a42fd97361d6c61e875485f7048c09281cc85f32d04598855c85ef25244a681ca831f2e8c4c0818f13090bd61c1837f038d0bce1c48387038d0bc68209050843b087474542eb843a3a22174c21d1d0d0b9e10e8e8485c70874741411182223682170c1111b3d0b5e0888d9c85ab04446cd42d382223662104c2091b250b361048d90858f08246c742c384123632160c2091b15082e1058d74857f082c6b942bd841635c215dc20b1add0ae61058d6c856f08dc68942b5846e3442158c2371a1d0abe11b8d0c8537084c678421984323382148c21919bd086e10d8cd284a7086c668420f9986094c1078cb48517094c658427997220baa052cb91014901865c8806084ef2d5c139c88b14e509be5cd875b185a1d62136c6f30eb109ae3af86e30e7101f603e81c684d304645cb42519d3a223474f421d9cfe000474042178fba1f7c3f087e3039e085649f8941176108460e28b9a841b28dc51c81ca841735a40ec8d6a8413361c6c481778dfe2e6c0bb8701173908066bb8be11af104466ca81df1b2d040669e81011a7d002e0058d4f1a7a34fc100800b045a08dc6a781111a06344c692800b1aa234b469b42019a2e2f6468c41119a7e34f467c8bd119f5002e1348111046e34541168d07043a33dc10c8ce7041608241068211042a0804005904f209a31da005c00b190908061008c92842b085464e4211842232aa106c20d197508261048cca8417085c66c4111846e08b41098219043634a46958d171a32344c6818d0519f233ec6798ce119a60444107820b196632d46578ca301be3282088ccc3197a32fc088825084d334b469d425384a6327c0e98ca084a7082c65142518d462e5a11bcd0903ba342a116c213043a33d2109c22d046e084c107820b198a331c65f8cb3196a32bc65180dd194108de10d8cd4845b0864671421d843a086c10b8cd6843b0864672421b999a000c667421999b6075466e42178412084c6644209841a082465c420d842208346544211842a084464d4215842a085c826904b18e9085e0058c82842b080464842138412083c65b4209841a0824653420d8422083464c42118422084c825904918e5084e0058c8084230804647420f8412082c6524209841a082464b420d841a083c824904718e1083e0058c7e841b0804646420b84123254105820d208a410c636420d801631ea105c20119110826104820b208e4114637420b801631f2104cc8b04032e44643400b971a31e2004c009184a002a0f8c0091846002a0f5c0091842002a0f4c009183e002a0f1c0091826002a003c00917f6002a002c0051782001a0efc005177e001a0eec005177a001a001c0051776001a000c0011772000a0ecc001176e000a0eac001176a000a0e9c0011766000a0e7cb93171e2eb20e6cb91171a2eaa0e5cb8f17262ea20e3cb8d17222e9a0e1c00b171600220e0c00b171200220dbc00b170e00220d9c00b170a00220d3cb7b0015069657d800a8347227400341a19136001a0c7c899000d063644b80068317225400341899122001a0c3c85f0005061642a800a83071c6400341818e2e001a0bfc715000d05f6389800682f71c3c00341798e1a001a0bac70b000d05b6384800682d71a2400341518d06001a0a6c681000d052633e8006828f19ec00341458cf2001a0a1c64b000505063228002827f190c001413b8c82000a09cc63f000504d631d8006826718e4003412f8c6e001a089c635000d043e3198006821b18c4003410b8c5e001a082c62d000d03fe315800681df18a400340df8be2000a06ec5ef0005036e00385ed0009036600385eb0009035e00385e90009035600385e70009033e00385e5000902f600385e3000902ee00185e1000102e600185df000102de00185dd000102d600185db000102ce00185d9000102c600185d7000102be2d28008815b167c00440ab88560022054c2f90009028e17a800481370bc4002409985760002048c2b90001022e0c78004810b0634002408383120012040c187000901fe0bf800480fb0524000407b827e000203bc0bd000901d605c800480e702dc0024071816a0012037c0b3000901b6058800480d702bc0024069815a0012033c0ab0009019603b8004809f01d4002404980e60012023c06f000901060368004807701ac002403180d20012017c067000900b60328004805700c40004029805a0002013c02b000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x1d5c5cd45798eb22e6a2b8c73b173115a6000886483d307a457e41eb83d62dca2b0c0051141157e0f885be81eb03d45ca455b90222e7a2acc80d173d155e0ee868a8aab261c5d1454d93062e8a2a5c98517451526001863c886307640a541e383c610c22a2c1df0e3503e607c8b9481e303c45ca40f381e62e5207bc0f7172900ce0e9803280f3000c03c41a983522e622a0c1af173106c60d88b988a7f076436a425584aa2e7212bc25717390ace00382b284b309645ce453d8e6e2e6229cc739173114de3998b988a6b07c45bf4533962e2e92298cb1b174914be0048b828a5b2c4c5d2452b90262e7a294cb1d1749149e58c8ba48a4b2c545d24117822e2e5a08ac115172d148e0ea864e8a431aec5cb451f8d7e2e5a278c80f173d0af64058b9e856300242e5421b97322b0439b4045808a18145cc40c7857a031c6ae8d5f1aaa354c6968b95025634f46a18d310436345c0668d18818f0ac469e84f1172a34b4698821b1a2e031c68c41ab83562e6218bc317063a071a28ecba516b21e64223451b880627941f245198efe0c1a28bcb9b033a05bc10845159bae1d9c6ec4513887e071a08dc11b172d14460e988a90c3a17e2136cb9b0ebe09b2287cb9b05fa114c3b181ce8a0f2b7427ccaab18aa2a8a252c4a519810ac61588d4686d30da480a44f786d2404a278c2b11a9112362468cec8393072467e44ed974621e44f9898089cf08945f1822889bf2e8c2018879131113767f78adf1fe1135e0ae808b044d0d9677883651de5135671487e51c55134e7a089b11e8513463b881f5039e00140e644cf9cca08b473144cd9c6e38e47148e2b1c3a2fe470a44cb9de224a477944bf8f9e2e7225ec841101512ee34a880a896f2074406405f80be18845cb44b1865a120c0e744af82e605c45ce883b173512ae5958b2517610eee572842115450ad64d689a917610aae58c894b17450a6e286819709b108de45a85ff11cd08b65cf822d055621145cd422d90922e5a109c6710d75082e5cd86fd07cd08265cd8add067504ce0b083e8821b043409988e484030eec4d88ba28223074c2fc4101914e2ae447740fd973a1bd43ef87d281a725544a881ca801708042558111041208646c2820b056a0a6c0058213045a08dc6b28d531ace345c69680fd1a2e354c67480d3172903f66788d050202346468b8d551aa633e467d80fd0d3a2e5a080cd131a0234446938d370202352a14dc29b1a4234b469a42b59a5a0ad469b8d4d0016359a255cda31b5908066e08dbf095636bc1008db0895708646c082cd05c20afe6d18daa84330afc25582b11a9a086415a8d388957358c1588d471a7a34fc6b08d5517b6354a158c2191a5a34d210dc20f1a390866107829b1a45083e15884ab095e086410d84a5041d12be2468cee8957072467f44a5894a2e5c65e8621197d129665e805f197d128e73880071ce5128675580051d59127e75c88ab1d75106e24f8b971ef6106c7be449f9ef6283c7be449d9fca2b0c7f3436986d240442b8900e86d30da45d24491a06207c481942b7a072002481d42b58536349c15b81c9045a340a14dc2b50922123414d449183923402246cce9172a0254675448b973a1bf441d87d6839333e40508cfa838b3bac77f8f011de23bcc7728c0b1db901fe5cd81c500fe0722244c1dd0399121e43b8988890b1bcc3ab448390e623ba240c9f108f727bc5d8446d8fc21f7c196446b955631645524465952a29f2231cb9b15ca0cec231888708c1118e210891288c30cec0e5445b97361d542298135039d115622887f5069d114e5cd83e702da1d52228c7f70ff60cb2226cb9b10961bdc1f34447974a2c4c62f8b1a885f2e945ab8a2b162510b65118a25039510ae39a8b98885307dc0fc81c6884f2cb450d8b1c8847222c4d24421917222fc0e54417818a2e5a02fc62300be2e6a209c4e5087a11ba206c49909360732204c44f089a071a203cba310f227944a98b2d07f510165d189851896261a1ffcb970d7e051435d43fb93022e8a1fbc26303990fd604980f087e30a5440643ef95d60f9a1f6cfc915123f2a1f5cba3039e1944183898687d3088c5e5822682b7056c1a543e78ea22e6a0c8c1df0936056c0f6819087c7073c00282fa87c31df43bc8bb0806b00d45ca43df915a072a1b4d00f20220da45998ba287bb1d64614875687b72a2c5478bb087b328bc51681ca87ab37746f943d19c52099c71543cd940a277a1e3c873039d0f165ab896311120f064d28c31133d047608e8b96877320545cf43b793122e8a1dac43b068d0ece4458aeb06910ec64d28c3313450ebe53b8c4f14f50eb636f86d487571be453943a99ff207a47fd43a79f923f2c54a8a97039d047e5cb82a3023d0e9608f8b968747073c439898882332e5c5e78118814302843398b9687373c54794439995ca229c55343979f12078c7c5439595ca2aba1c3d01b070d0e263ec8b9c86c30d84812438786c2408a1becb51168e2ec21bdc43506e90de65cc873f0e690dde5cc873502f61cca1a9c35317390dd65d28589068d0d465b1835086e720cc1b8c7610eb10dbe3b0876517610db67e4849d1f950dae5cc87410e690da6807857d20210d9e48e8c2d12350d8e4738c5311c90d8680f81eb20410d7e56088a7154d0d763d187a103950d561978b1286a72d641a8c6fd0f9d)) (q (ReplayFast.packedGroup 6 0x199630f83b28cc317fc0e5465f8fc219a42c6465b972e282432d465d860e073c43f89a48cb72e5c338861f0a4104d630188e9026a10aa2fec5fd0221195e5ce86f10fbe164a0c1c18302f2164a089c8e7022623ba1d1cba306160c1c32c83a28cab0c1c0e788730aa9193e272829a89fb13f426c464d973a1bf43388b63097d192e2c58b95019200ca324cba3167e13b2323c81d0771032606480cb038d095e12a8be504ad191608881ca8c871bd42c9464195c214ba31fc20303fe0c7a31ecb9b15d6082a31dcb9909d6057c31d819b035518ee5cc84eb02be0b240d586398332071a22dc913122e062422d46378bfe044221bc439086e071a152c037054918d60a98171086118865ca80c90c4118ce0a98193086118c65728aa28c5f287450f81ca8c5b0e2461f858c8c57071c214814a8c532a1454381ce8c4f2aec5574513861a032c01c43f5887a144a152cb95051a0fd214ec29d054a2eba0eec83510360772312c037019606540194623907a2e72103c207040a071a310cb95051a021c078461182de10c2306cb9909ea057c305c1a917d606aa304cb99051a054c0d540398072067c01946078d1a148a205c40b13e62e8a18fc31f0642071a302ca271452072a300c8850ad117ee5d189e507f517e65cf881d0a5517de5cf8699057917d65ca80f9179a03ca2e0c08f01e916fe7d48fba85cf3e747b882e68b7b3d1c7ad45bb9e3a3cda2dccf1d1e6116de77b8f0c8b67094477045b19d9a3b8224fcecd1dcd0a46148849e8947128c24f45a99c5e390a2d3ce2f1c91169624e8e188b47380c70c45a19c06387a248c4911be50ae615c8dce8b3f36d46e7459d85723722268cdb51b91106e20d84d10b823e7a20dc41b1f55134626882e70b7e3dca268c4cf0b7a3d72267c4a10b763d22250c4a10b663cca250c4a10b623c7a250c2e30b523c3a171c2c3099e3be2161c25109423b8a128c25105220b0c1718e9484a30944767429189a20a442d38e5a89a312dc2d28e44896f12942d18e30894b12742d08e1a893b12742cf8e04893b12442ce8df489230b4c2528dde85a70ae41698dca85730b0415c8db6883f2e7c0cb84b717310ea6505841e85df1db40f684d0855b2e7c4208691101507c641381f113e22b2459e8b7e80c70ab403142dd8b720bba129c5b705b9083e1078d4304a612746ad42c1841e0b042488d4486d30ea41b445c58b8a0da22f9cfc71fad17c67e28fd68bdf3f1c7ea45ed9f8a3f522f5cfa51f6d17a67d28fb48bcf3d9c17545e59e7a3d522f1cf3f1ea5178679e8f528bbf3c5479545dd9dda3c0a2edceef1e0517667778f048baf0b5c76c421d9c9e08722eace510439174e7138e3a8ba3389471d45cf9c4e38f22e6cdfb1c1d172e6fe8e108017002c6f545c9801637a2107c5c9041e347a2e4cd1b1a650ade81482b685c3409c15b42cda05240b215fd0272059031e0638dd28517031c6e8400b818e002c6ea4219851636e2063c5c9057e0b8416680c70432360a2e4c28b1b79171e1458dba856f40ac15b4361a03a0d821b4d00b06d113de80384f687533f8c1d445c59fc20ea2246cfdf0919170e7ee848c883717047cd42eb9ef20baa174cf7705d10e5e7ba839708363e0a1cbc3971f2117062df85c11ede106c7bf45c1872e3e322dfcf590b7b3d142ddcf2f0b673c6c2d8cf0b0b533bd4267cedf0943094476542d79d360b5a16ace9905a90b1e74b82c6893f3a4c161425185c6127c2508e9104a23a82250c4a11d5d127e24f8ebc843b398410e42bb9cbe0aea157ce5d055d128e72c829085c7169c17184a31cae133c73344a3894639d22d3ce410b4b38b42d1ce170b4338042cfcdf10b3b376c252cdc705a70ae46d942c19ab2094a15cc49d094a0b4c1608d7b1aae0ae2252cda31b4912766a084919a3634ba0e4ccaf03910bc665681c8856f0bc415b8491206d0ade15b903e85e30bc424e84912069127615b903c87530ea47fb849d1fd90ea61d49000891b12347fa849d1fd512361d48ffe85d70bac20d8f8685d70e5c7ca42e985d2106c7c242e9872e3e4a173c2e708363e02173c3971f1d0b5e16b82e704a23aa2173c4a11d6d0b5e24f8ec485ab0b5416b82511d4d0b5e2508eb485ab127c76142c7858e0b541288ea485ab128475942c7893e3b02161c2c3058e094475142c789423ac2161c49f1d7d087610e82c3099e39ba161c4a31cf90aee17582bb099e39b215dc4a31cf50abe17482af099e39aa157c4a31cf10a461738291099e39a2148c4a31ced0a2e14582d7018e35fc163428b9b4636a2129c25305aa0b0c15d8d7c84a7368c6d341c9855e0724246829104a60a2c252458b808a2e52241c7dd0fc21f8c3ef81cf0902120a155c56f0afe15ec15544238b16108a0a5c1d9033a05bc0a544659102119226fc3f909bd166e0ea86570c9d12165cd875f0909126e5cf884109750fbe02a8b9b0c460fba14bc1f1052e16fa1d6c1d90759056e24d815a884f109c5d2405980aa2e6c02c8ae50ea100260048b828b3316d4553426b84d62e6217fc1d905fd06be3b681ed1aaa354c36384d1026e2e520d6cb99035a2f740d7455d974a15746084119823204721b9c373173507764078b9e817f077405f45978eaa2e6a2cac55d1749164e3eb8b9c8b231f4c5ce458d8faa2e722c2c7d11739001e00388568afb) (q (ReplayFast.packedGroup 6 0x72a3a7c74f06cd17ee04980950bf5045e08a8bd3022d20ae050899a90232e7c34c8810905327f44cd459b8b361fe2413c76705f920963cc882196b62c7a40bc0a9039920464088b9e902b20f425f481380a2046204ac095172917de2fb8b9e902320742ac480f8f1e2cc458f480d80a20472405c8890ad109664fe83b284ab2e7412c8bcf04a920260a98803851a0882400c15708dd1ffe56e87fd91621d1a3fdcac1155d1fe614a822084ef2bac13b47f38fe62e7a2fbc83b0bed1fde50d8b57163d1fce41d85f880d309a4034811483433bec265411391de044c0d081ce8ef72d64296473389b613f20f6cdd71bb207b40fa81cc8103088404082248a3f187c28f46c3824e04a45d74167829e059c218459d80ea01bc10f4355974a2d641aa42c1841e0b043aa8d3c89bb1a4430d86368923137439941c98e36370c5ca81c91a5a16745cd83d50eda124210cc71b1b8a2e6c5cc8db10e4208646e68de08d03137434045e78d86179a173c77b0d860b9a20dc71b0ef61b0c365849708363efa1cbc6c3072d171e38d85c68947125c25142518e36125c36582511dcd0b1e24b82c6896f1c6c36584b71c910b5624b82d48baf125c2eb428b8e360a2a3f8c71b04310ae6365871b0571031e38d80c685871c6c24b86cb05850a4636584970e360a422d9c6cb0e36125c2d945a58e361b2c2d244a58e361b2c25244a18d96125c38d84a085c71b2c38d849705c63c323f7c6cb0e3616723f5c6cb0e3612dc72147e98e361b2c24842d38e361b2c16942c18e361b2c160420f8e361b2c107449d8e361b2c24e8e1e8b9b002c2e645cb8016172a2e2c4dd0b890da626e8368891b137424645c389ba170a2f5c77b0bd517a63bd85e885d31b0c17442eb8d863da417547e78ef63e823ecc77b1f451f5e5ca80c507e603d216cc87b05b22e8a0b9c173086106ae5cf82ad1082072c34682bc808f06ac02381b0897b12f45cf4723972a0ff439147d587a238da3e9c7fd0ff2073a07bc0f7178603d236ac8870da91f462a68c490a951f3e5cb80c502351f365cc8571187210aa306cb9900860a3430647cb9c520a14715430986120c3c0e347c9974a1e645ad852c8f8b19a44cf47c3973a2d6437e85928f7b1b2c38d82d307aa124428a8dc48f7722f43dcc9fd13bd1ece049809507f51eae5ca80f3179603da3d4c08d04c608a2397c57b0e5d1e961b28ee51d8e3b42398c4dd1f861cc42f983690b861de61b084f7070e1de23cfc585188212fa394c83d0f2e1ca23c4c8a31152072a3c0c795173d1dd64538aa88b932ae4556400b8e3617243c08dc30efa1dd400547818516002a3bec7211b5d1dee7cb8a311f311b2e0e48b94892f125c3658ba28d872e543614779a05e0ada3bac219018d195632a8ba28ee701a403380f4831b17fc11b818d11d11dc628184d881e300dc078476d8a2a36c23adcb99006e13943acc15f03551d5e5cd86f10eda15e2026c04d006a00ca3aacd550256354a0c5c18b14f506260d0818913391a1e3438b9a8ea7072c1ec86fb0671197e32f8b9c8ea3015c3a6474f834206244d2474d806e00ca3a5cb9b15ca187c22d404b806a012c01947498a0a1362386cab90e191d1e5608aae8e8b222c53f46eb97322b1c374834c834b2b340d28a7c8d5b072c37586ac8317062c539473f810a073239dcb9b0ebe1bc413746b7865a1ada321c64311dd1ce65cc875f0dc609ac61385708e6f136c5d7400996a60022350c75f039d05264cd86a1134a05240e747358ce2266a399cfc30be61a04398cfd11fa60db47dc8fbc8e5f024c38241e79bae079c6ec472d9c521fb4715472b8a2a371426847298cd612fa107cd2d041d0bc602280f083930bc402281c88e4f3b4477247259bae1ddc6ec472381ea010407847219bae076c6ec4673924e19ca38ec30707820cd44418667039d1c6e6bc81611aed1ab610686ac8e332e6c3798a7b030215e238bcb990dc61ddc29c4715935e199c4d047139f5a3ef2388c7f1039d1c3e046840c85b72e8c43d8b8d05b51c365608ac30dc22e6235ec6bd17351c2e15f82e08d772e6c10586fd0d751c266ff8e0682ff2e6c5ce86f10af205fc1c4470797362e74378859302fe15e2382c15f04411c0e49386768e0328dc36a46ff9c521fc4715414d82d605342a546e182be11d20bac58d02ea12fa004cae100111b5e1db815107f51b5643585688da70c6c18a81c68da3245c62689188d9f185448b439995820e62366cdd70eda3762365ce8d05b23a3a362c2cb038d1b0e7b5840b1ed9125e746887b1d1d125624b84948d8326940a4899a8d7f1b5c29f46bd8dfa2b7410586bb820a15e2355c7dd0d551ade0e784b110e6190e61388ec827b2e743ef8642820321e40804097812e03c209bcd551aa604dc09e81cc8d6b14fc0e546af89fe136c26c46ad83961b6429f46ab8fc62ec2353cf391e9d1a9602d86248d4321fc4d281a112391a6e3458693860e2682347c32d039e21fc48e468b986619a432e410f8a6e043c29c4689986e10aa343cadd04151a167e08fd08d07222c56d891c840308040e646818b8a170c1b084f7057e0e1c1704495892a2eba33fc04506c519f6442886d144615a233dc7e1039d19e67038e1c8ce719cc62686788cef180c33b46798c2e2b9448c4677958219d64748c4911d519ce30b8ae5122d) (ReplayFast.packedGroup 6 0x274e5968093174527464e689930fde0f543be87e8939f169c15749399456147242fc15f12711f9642f8edc8b97405c5b29018870b0e144a78f08870b2e8c1c28f08899b27346fc85ca850b388c26642758fca09d45ce4281850a0a040e6461182aa18424e6cded03fa37ba3eacb9d1c2a38843ea479b974a0e020fecb9f0f3607f45ce499d816618744ce49c988ee2f8c23949c7809207324e2c82f1f81270e5608aa88c73066c31c49c18b52128a4dfc61d123126f6440891884e338a41388e2a937715bc11349b782be26da4dcc43b0ade1b824dbc28d0f5126d620a80c507c926ce4c98b971a7e1d54169499d88421b424ccc157029526560eb89939a2e033468c491b9c12387448d498f8c3e282448f49898fa23ba24c3c6c302311b8627286e0930b22bc45a81ca93071e2c3c681ca93032e8c4f283b68a9b0254049854c92ff0d745cf497d94f2314453d497b833a067c1884979881e0fcc1f2497383360664188464d973a212c3264971974a1114426496f855e38cc723496d8cb2073a469c6fd14fd0aee0aa846e855f1f64157421d8fb2173c711821d1c6e175c72585dd05760e6c3e885e11dd221d477f85ed1e26234c34044a38fb2128a4b5c7d9057517563ec85d492d31f6410e42c38fb20b0a2d9c7d90b650b8e3ec82e292cb071c0aa8437081a0d2a4b1c8410b2d12467dc83971f8212442f98fad0d023e9c1f68fd092b7034402a803292ab0c8c139495195ca2a8a410c95d104108ce120823309cd14ce5d28b31129614ca4a2cba512ba14b24a1cb9b0c3e0f9a384ce37099a13543844151865a12c43018674822705444bb8971022524e62bd8220926f2b0c51e8a3108dd15f65cd86170af924d6191858914e924ce5b1866f00e524c65cd86f30ed215e2497cb9d02fe30cc383492d973a20ec43281cb0dee0e223bfcdd70efe3762495cb9b0c3e2104229491b87a238ca431c10f10c614e232dc65b10962e5a48ac56b0abd243630e8912920f29cc6318a74920b3f347e783ed1f4e16fa3fbcb2d0fed15c62b88c270a71197638a865c9207206c4118bb09203185c3b1859691f700140e748b3811a03ea249c503092522b618388b30cd20cd2290c66d0a41099630c88ac84bf099412f8bae90db027443648f7903220cc295479395662b4455747918f221e4c0e548f590762e7a26bc07109ae0732479cba512ce14b2072cb97082a015c01980e504d11f6672a82951ca5031e3ec80c70d923732063c0c71bc91b266eb8dd91b8a2fc46e146c783a60f62224c6c70d92073a0b9c1f7089205ca478c093051a0884475cbf3043d238e4588a1911bf2b7455c8aae85e72e94179486983361d421dac3b5174902fe3468691039501ce4cd8c5b133901be037807310d202fa46bcde10a2a2312469cf251fa23ce47e08f4f112e20ba462cdb10b3e2e646f08de30e42370c268433792c60cda461c2571183134c7a548bf97321d7c3728538917b280450583e4916f1bf456e8a7291670c1c0e78883134922b65cd884b041522867e6848c913f38a41408e2a8ba720f415e45cf8ba6173c7148e2b1c4238545fc8e128bd727944a989de8bd315fc596884c8bcf179c2f542eb85d617aa163c2eb0bd10abe15782c685170a2c6f247d9818e379a2f5c7d90bd50e5e3ec8fb285af0e5c7a38f6085ab0b5424b82d71db51f9e16a8ed68fa30b5476a4397872e1f9a174cf6505d1163e5b4858f17390a5614a8b948c970044325456995ba28ac3a340b9817215a23a8c0c30ea11b5645186d48e0322bc380467d915e19f2323c647173d18d63c686530c0d0c4e0c9863483bb07745cf4039862600e23a9c0bb0ea5065602a81948a2317fc28847878fa22e8a394c7291739002650380088b3f171c2cf45c18b822e5208dcb97013a046a291c7870a451e7e3cf8b9c913b2d5c294489b9662149a44ccb5b0a4d10963c7852480c7018c21248979ec60ba244ac94d0cda0cd2449c94b174922465158ba4911f062c0e74569816a252444485688afb1d8c2be488780ae047229acb3d0a691e163a981ca8883110422181c68a47194c2914753816e02cc3c2875290fb162c29b487b8b16239a066c0cd172921de5cb811b178e047243ac5e70bd1065606181950e9921c616987e907aa1c846e143bd877a134c5d1486d972e046c5e483a490d3019c035822490cf3d2c12bc7e71ebe0e5a03bc865057901d612b8b9c80e701cc03b822480df01bc03a82248d431d8c35041e583ca0aca28ccdd71bb21c9428c48658f2e1e540e548638302073a1decf41077a3d0a430c83d172d15a6216886f0ad1217e7788c0b1de516f62de82e690bb2e7c41d852a87bf22cc1ef485b8c3e245a42cc6990d2e0f6242bca2f15450ca6445832890ab163461d859084e72b6c13940f781ee2e52038c22100e2089a429cb9d1c261354428ce1d1c650b062bd80930455075e5ca8d2d058106d601e81d703690fde13083f6854b2e541fc8b9501960a92427cb9b0ebe1bc42bc484d974a16240fd855c86a30d445ce452392be19bc2914849973e072c1ae869705791cde2708736899b38e42668e131c39211e5ab8426908b1cb437f81ce9073054c0da47d39c521f4c71541f393620cf20f7c1ef03e62eba060c0c10186071a41acf4f1fa23d8c7e082e9105f1f647d844078126101a416c6990d2e)))) (q (q (ReplayFast.packedGroup 6 0x11945b2846f08463f2c4cf815d02ae282c2598a5501420c4417d83ef02391ea627e8509136a105420086c306b204621c3cfc1070d1d4628d83a3167a2cdc267836f146d0e1e2f983868d730c1c530429f973613f42848979136a1054200825f0d862ebc08c829f0512017c41382b28ad313f42848979136a1054200811904be03a436180e30aca0892104c13b172a109c2638a6b173e2e6c26184b90992131456d884114c613f42848979136a10042b48b9b10822b6c13682090416258c1f3876702ee09522b4cb990ea20c440ec856912da28b4202456997320a3412f81530c1203ac1144405817e284a12ac25f04aa160c3618baf053e0a2415942098c261ac435c8a1682772e7c5cd8427098612e456d8b97108215a409d868d0d2204b41ec8b9b13c62414202820882772e6c5cf8b9714261ea42138adb098e130c5ca8b9f17362e5c42084b914d60e2c1c68569070213240968a19027604b43a5817712fa2a2423c413b838e1d3402f8963067604ea3d4c569084e2e6c56d84b9172a2e5c5cf84c309920a340968a1913c6237c3ad8b9b172e21041c084c3097213242628adb112a2e6c3098619060e0c441468b9b03b21d2c0a989cd120a05dc3d481b10f0e15e432882ee912b0f9c0bb874b06211b1e0e586358cda18d22b4c42717362b6c5cb8b9f10822e641368a690ad22e6c4208adb0d1a1b1c44a4569973e2e6c5cc8b9715b613142b48427108209b42618a6d1736187c5cb4a6d92c61d8c1a383230cb92256202833b14d9101630986a30d52285a09dcadb04da2e6c3b1830703a62e5426384c5120a12f444a813b1416146c2024a6d817e26145264a6b972a109c5cf80c5019629a24b6c38112da0c42509c841097a310c278496d973629b40ec86130c3229ac0aa84cf086211cc0bb8a1312fa0c1c54a896d0f0d29b61f3817702aa10c2535c9e3167e0c1c3c38653120b261405c81ca91bf286448284bd11be22d41ae4a698986132456d831117362e5c30f8b9b10820f9c0bb8a388a1f1c7438a80d50a1d0d961b28ec68ad315a425e418f972e2e6c0c7861f1412148232ac655185e0e8a27bc4c7098a2b6c1f289b5141613da24bcb9d16c61bf432687290c321e5424b4a678802157a531c61f14120eca530c68f0846196417c878694bb28ac5ab880e94b3160c2b285948ad31e8c3d085688dcf1b9c5274a518b6216da526c86b1015292e4318a7c949326bc3c34427974a29245cc84c30972057c2134117822e2e5a212cba516621092524cba514562b6c3fd4a4785f60462521c42113cd28fe5d28380947b0ff41f242759c5209d471543398df20ce251dc0b310e11b2e421852e88cb3cb426986ca875f0ebc23289c882cb053c0b244a18942134c2de43879f723ebc38d8fbd070d28e60ab84308ad326142b447fb914e1fea51bc1610a7128a637b853e8cbb282432e450f84da2e6c0e786130a1d0e1e7e98386944f27dc1b7449783960f6424b4a17860e0cd250ac88307811f164d787c494271bcc54b897c8c4f28643134a11952a15824eec88b13b927360a989cd0e950fae1f581ca90df1e543cb842110ca10b44f5460190de288c30049eb90de1802450c5ed105e22823bcc48d0ef11b2e2f086cb10ea17b24e6c57f167e165411a822693272ae44538aae8fef252c3fb43af81aa03641d746cb9dba3b4c0e28ee513f6068479286ca91433f047d68fd11f7a22843bc417382a605ca486ce29050238aa440c38b071a0c440a9862a875f18a453e83af11021bd40e746cb9e72283c7a78f210d95063e210818e8e97054c218412f96c609ca07fc0ff025e165a0c7cb9b0c3e28241ff874a829b063c0a681ce920b252c4448700916f2a345498bb090e327ac0e547d9952a073a27bc88b09ed1c2e44587d889ef24cc5b188b7154224341ec4387891a0da427b8361070e1c2a3ecca090ce22d8c039471b9f723ef448246cb9e6a225c7a5882f04ae3f047d68fd11f7a0da47e68361091a1c2c2e5c4f7070d158e5d285630b061652267c57f167e11ba24bc889116d075e4c981d68923172c2484385939a264c43842e7870a264c4e687d905ce125c365871b099e3d6a10ec3850b960872398c5cb0e6107264c989cd03911ef64e689930f791a062e5868088370e144e689930fb2106a2dbc3850b6d09464e689930fb2094225bc993139a12da2efc3850bbd0e6e1c2839a8573264c15c4291939a264c14845b3932627342d945a5932627342d244a59326273425244a1870a27344c987d909411fbe4c987ee8fd7264c4e687ea8fd3264c4e687e885a7264c169420f9326083a1eac9cd07a912764e68993093917364e685cc801727340058dfb1c210d862e58360870f172c1c34a0f870a3c42502c9cd1bf1280e4e68df693f70e1478949f58afe15bc29241e98eca07a21cacab91442229c1ca442794562d5c29484270afe11ba23cc15f0ade11e24f5c3d90df629ca4f4c32d0da1279e504861b1225115602f86d086631154198834e86eb2d9403942e3974a130c25c84c515b60dd41da815f0ade04b45b284791432222c17149e38de62a1c4be467b8fbe19ea4f0c155086127765b188b685c72a2453e412d82be15bc237411b853e04b408d416582ca10c2161c9cd070a264c16185b70fca0b8a3bcc5cb06d21de24ecc3d11c25275671a8dff0b45) (q (ReplayFast.packedGroup 6 0x1f5e5cb81251025183e5cd8833126107ae54881ea8bfb15cc47842878df62052128c60f0bf904de6aa8d5304a204da13ec28704fa1b0c3eb49d59696275245bc8b71f9520565ce8671102927565d889f713451fae3f584a2939b0c0c1fe89c9982226d2342c6851f9126ee45d8aa28f3f2e745b1883b0f3d25f61c6897c8d972d74365497d862211040c9496d90761e0c15e491b9c66273a08dc11b172d209e413891a896f095c7a58f2d1e69063e5cd8b971082063a157c4b7055d23b64768c5511c9258e3148a7c9287222c52141c59402071248fc9270c2e247a49ccfcb074e294c3e24937830229d2382c56f0e0913262f684c8922b261452681ca920b1104096490187aa1682248cf351e9e12422d4c5a507a216a2471cb290a511e7e37e879e8a8306c45e185408433086450148c5918a280a46fcefd141d2206116852a884b2e94106842490973b444334827910238ca2b3cd3f041d157e5cd884b104d04c66aa81311aa506be1ea81af1bb113ce23b8bdf08e10a66279856708020a642af45d3817e174a46bc3d909f122565988ba49103135470a47b58c3a0f620d7cdb1035e2e6225ac881094512267e48fcb074e12d4259848884a300142244193832609422a5c7b50f6e152a25dc83d0975223e1cb8fc09103168c2d446e79b622e645cd8dc50e421b9a0d0ca0f0341219e772870e90c3219c062886090cf033415e47d78fae2eba41ac56907a238ca413c6f7128506be1ea8385035e375a400ce4b12d51ea67e48a891f9511e621a840d08f11d460af89ba8e8f37845014719954e319455142ef85de3762387cefb141d1b9e26883d48db307fc10181c68d73011402188e688cb229c2324685892e3f2a248c8971e9612422d9ceff0bc227ec43a8f250bda3ce42d9422384462f74112468187aa3822325c4f90c4f24dc553449184ae12422d1c3d50b45186e5618aa68c2324e45d245c99df6283c79044f78d7613da2dbc90d000a21122b4ce090ad116ce41a86808b4f0abc7048e470ad3384c4298e1d13a9142e79a886689ff391c15744fd87aa382470e422b87ee08aa147c28f122913de38c888e899b13d409644c98d0a1a0224bc4b3096a0732232ca1915b61722228c3070d1e073c1968c4d10e61582213cb9b10761cea1d7c7ab172a00f438780f6870f24045cd413b82762e7c21384c309722b6c4fe81c510b21fec4c9812d173100e602a80c300710d6605f81cb0c360442198ca2b0ff50c8e51686d485c721e455c86e685670a841344297832a0c42148c6d90dde14fa128c2050c2106ee2288330827704ec2138b95098612e42638291172e06ec5cc812d032a286412881bb17322e541488b970986109c263813b032a2202128cb9d025e05dc18881ff0c6506ee5ca8291172e031409d850d1116229c21384c30972131c2628adb15820b8c4538427098612e456d81bb0c4e04b20ddcb95084e07ec09d8ac1098e0a445cb80c51116229c28584ff098612e426484c515b61fec31382511456082402a864b14b215bc1da81bb08de0c8c50583bf02c201cc29b80a1052e0aca171cb9d16c61f141718a191392082416b832d123a24641888a0b00be00e428d815085c72d8c44588a7025e0ebc37a81cf065a247433b8a0b14790b5e37a8a9714e90ace361811e83772e5c15180c507ca0fcc200825f175e1b0c144811903760aca148cadb114e109c26184b905ae2b6c09d850d1116229c3858b9d13ce109c504888b098a2b6c3fd8a2b07b219b414883b485af2e640968a1915722aba128c8a7098612e456d862704a107960f2853c853f199c19a42918646266a09dc13b1736109c26184b911c604b409d88b113ca2e7c56d8b990e8e21644fe89de84ab17fc1b5863684a30c44104c56f100107164f288b113bd04ee21381c503f604ea0ebcb3d166e2ec20e2cb9b173e2e5456d8b9d10761bf434386bb16c615e424b8b97018a13dc20183fd1116229c09787c514ea2a6c0c084b082772e6c0e2813a82270ff455c8b3f0c92137c32989850225071621384c3097204b41ca82e282772e6c71f8b950276082421384c714d60e045cf84c3097213242628adb173236bc56082551076210c0e28a5d103a158c39c87a9114e19cc35c8a0b13ee1d420e2c1d70b8e031c5028b9b1b86373446b8a031c1a2e543aa8d3f039238241428e4b12d6385448d8e47055e1f9c28a84cd0b9e25a416a83811e2e134c7968f571f7234b42628adb1bfe0f441488ed3038a3bac12889fb0bb2177c79285e11e723d3c44b82eb053e2e5426384c30972132426283590ad10a7e76e81a10ff6132c2d98a0f145628642db8f21200a3e9c2dd85b9118220bc16b85bd070d09565cc8b95027608242138a6b173e095452e881d15b62e641368ac1098e0e045cd84c3097213242628a59053e229c33986b9141627dc28d83a3166e1efc29c8a07167a0dba12acb9b15b62e641368b9502761d540eb85c71b86373446b8a03041234fc0e48e091b5e34b428a849d018e13345028e0d0b9e38fc4b482851c9625ac16a8427098e29ac1c08f171eae3ee426184b9099213146ff83d1094a38cc2d485a709460abc76987e7038a3bac4fd85d90bbe11945cd84fd0a1225e44da85690802017c10582fd07ce1d9c0bb825488cb1fec44588a71456286433990051f4e2724183856f068e) (ReplayFast.packedGroup 6 0x28ac48a8529155e238c348823716462b3456c81dd08f50cf600c8ba5129610ba176cbaf04be0a2411242df8106087a16ec019174a2e743cc894b085d0a0e1c9839080db01b410f427f81d2020213cc6970a45094e1d1830713f5059e17b86c6814b067c2fa4019863216d400c406d850609fc0e640198876143400c8bff09b225ea00cc01913ca0bb45cb839f0122017416c850d082a026c56082db02ce094c1ad401985da0cc45ca850d172e017420a809b08760b641c089b5012225ec16d84030e66136456082df08ba006416e827907e610044bd838d172e03142b7843b109a028c188895b01ce09a443b82a9014a01ac03682b30b020cf213cc2790b4a229c4774167888a2e544bd83d7078622c4473858b12b61eac18882fb03fe059a189c1ff0625136e313877d0e8d0f861f0842a88cf16142c88c4717390d6e1ad88a5125223ba176c4671729094e13c825305d9119e198850d0cae0c642da843b0ade193c1c6838b071e25ec26c8ac108ce1c2c5ce81fb13320ed431585870192074c02d803312f2162c26d881d0c6a14dc36e891480df02340374657928e03ca1c9c2530725192e40e89830ab1188e0fe81fb0c460af2316ce0710a213fa14dc4eb0535189e2cf87470e561e42109c83d042518260ae83e9011611d2051c19d03fe05c451c409b8136028c1ad4605972e048c43645e98f3218143b5426184c217a2300c6ef0d7d17d60ce81c68bd305741f445a980b6144a2d2c05d082a24a41ad458f85660aa413480e901c608822c6cb9d050e174a26dc4e109b6119c12f83e88aef229c55c8a19155d15962d488268a0728cc36a44c78a4e31ac29244c58ab230d429544c39c6625aa25cc8b511ad11f65188aa2850f2e745b1828688b71f4450f444d80e207321f5c62d17390ea6338858c86a72e5469689b2859b3bfc2ef413b8276192a15bc7eb0b4a13544e0426590f204b212ec627154506be1328b9a82e728ac0b941ad91761ed44a8418f9dba132c5284173973a2d645cd86fd06a61f0c35d814702e5062e37f87cb05dd060e146875882e729ec0c58183039d04262bb8a66820f2e5c69e81ae82070b3415b40f9934231344cf40f38d2a0712078c32d0fbd02ae5ce883b0f06195a017cb99005e10ec272812c812f2e6c5cb861f0cb6113405f402f8db600bc282813a80c70c84188402f8db6130c5ca86db005e04ea030ca090cc9016659f8a22805f2e6436d80590bd200bc4d784df070226bc3c38095051a05cc1c58311019203c2017c3810db6140c30080590a0213ec5cc84c5173e2bb44b9838b098e00bc04a828d03f605cc18880c9006e1d34031874d006e07ec14685e90b12140427d8503173e2bb404b85f500c20fcc20084df172e097c2b2810702061b0c12e847d03e5018e03188a7031d018e5cb8063021204a42b283e50446100412f4063812a03e2030c8a7031d00be1c58b9912e617a4276828d02e60c4406480370e9a0f940798109015600bc03080630751063e5cd88411412187c22d40598db604ec1c08059072a2e6a02cc6db172a131426388a70ade2e644b98b9d17362e7c41d850310f22bb425c8ab90cfa063c33980c500b2102c28d8a0b10de1a6c2c7859503fe0c4401b874d02121eaa02cc0c5173619cc5cc86b90c1206b4188875703a61d3402f80590da21bdc1f54a238cb22922328c9af0ca21e1a437cb9b173a20ec49784530c3a21ba1f5c92107d50f3634a83cc92331f9c77447df8c2e2462300cb9f15da180232bcb9d0de21f7c32b4107806e00cc08385f485c30b845cd456b865a1a3c30b86d08acb15ac2b2438998660e22300c8a515722abc5118a25148515e65cd86fd0d7615e430081ce94c328745264173833205ca170c1cb0c3a20ec10542bf857e0b82429c6fd14c120863798a748ed72cb441040ff81fe073a32bc3891866195a3b4c85309fd11266aa84491aa518063b4876b1761157e32c86690aad063e5cd8b970abe196c3468b97031e108430080be94d3288c4f34a63841e134250fcee910973bfc50146ed90963c8236dcadb114e1c622b2c5650d8514fe51287950db61bb429f44c5898a192a461cec7143d19262dd88c28beb03e407985f5012a1922530cb631116241a41acdff1c0e168441a4701910a1c0252ccf3b1e9d294e36880ef0ce9290e4168930943f127c265870e909b10d42b7884c94271a5c49847eb9bfe12944e089d90fd519065b08640930327944c089fb985e15524d1c9af13450bbe1778dd68bab073c183855681cb032c18d80e4852328bc3c5829085ab175416a496992d20b522ebc5d50bad0d864b485d6859b0d8416642bf86c20afa2efc9fb0bbd28164fd8f26940727ec792428b85162812063c0c7140925ae726896a8f23378c501427d84fa2e522e9c5d3173d10162028b9e8d5b1e4435648e391c62e9225dc4bb173d27ae5098b9e86632b6c19849e7929227aa4ceca5917492556058899c904f16244aa45ab8866065c27287488327110c0c942998b560a6226ec8a909b91c064ab8700875b1e5450f86fb0759018602f80608ad3209c2b445a9816e02cc1ec44a38b52128a325c8a715b6279c5cc815f0ade192a48ac3d9122928f65cd861d141f20ec34349e7974a28ac27c493193ca1ee2159cb970d860acc5d74815972e1b0c3e74813973a1e5c337883b06a1))) (q (ReplayFast.packedGroup 6 0x3040e380c903a625e4070805b068e158c5e5858705d903963858b9c81c31e843d18b0f12fe261409940c385ee245200cc019172902b625384ad0d85027e435887b0185006604f8019015a20744bd843b0b6a193c28684d909c62b0c4f288b1026a2e5c20a805d0ab214ac4ed89d7045a045c0508a1704d61c5c19940ad887616d4327809f172e031420a805d0a1a15bc4bd80e100320f0c1c0838b071e16d4286897b0876136427188b113ca2b0c04f8b970c9e03140fd86d9173a074c026895b0b1623a42d280ad12610386070838f003225ec458809f12620f0c1c0838f0b6a143421d84d909c622c44f28ac30c9e2e5c06286970d3202e4188804d12b6162c47480ad0b4903865ce82a30232030408b831112b603942c580e10466088410881d102c21d9c10d40b983b22452056c88d11622794473886b11d2275c1d889af135226b44bb897501da223445889e5172e031420a8295015a088c17281df039a0bec05c40ad8d2e2d8c42c8871034a02b2076c13506ee0c2a05cc77310ed02b656c8902813f0e4400ccb950a1a10ec2da897b09b2138c561864f013e006405680b9103a131205cc0b90a1a10ec2da897b09b22b0c1f880ed06620cda076c0b9173a20f415e40ad972e01744da8415018a0e3c1c6838b080603b440e811301ce030c0e3888b0a5605ac11b852b10ba08b41998717015905ae5ce82c902de08143a18a37086103b65cb80c5082a0174286843b0b6a1364399888b021e15bc1f9838b071a2e5c06284e1087605ac5ce8b630ade0fcc1c5838f172e031427085430db2256c07680eb01ce09a443b822d05420aa4050873707d6267c13e821f08be07ca0b5c16b172e031407680eb01ce08941348877045a0aa4050827d07d505ae06181c702ae11c41f480af0b1d044e5cb805d110209a2087c11903f6266407380c3062102e605c881d098902e64bd86910b6a0e3c346850d087613645618915050e131414a833100b502b64538150813f16d45ca809f0dd2143421d8abb103a193c29b8b3f015a02e4056809f083e204434b842d013e2074374843b1576193c29c8b3f10f2293c0c080ad13ca06740cf810f128e1fdc12982f281731364271887913ca17fc45888ef0172068c43186590f8205ac1c7898a8173293c21686970ab102b604f881d0dd210ec55d864f0a7214dc59f838112f617fc056809f103a1312056cb97136a0e3c0f084ed0226194c0c0842d05c5027e50c8abb0b6a1fdc05c80ad013d030e0618032815b10ec286897b09b2138c43c89e51162190c47e8aae813f0e4c5cb841500ba15bc21d850d052a2e5419b89b5018a25ec1f984010e661364234809f0b2a1fe411380ad01c6090a1c9cb95172e105402e856f087614344da80c50a5625ec116873309b209a423480e901c60cdc110809f972a10041c5897b172e031420a805d0ade1b644ad80eb01ce027c1348877045a0aa4050827d07d502e62da84c50fee0e445ca82950ade10ec286897b09b211a419b8b9d0ce202e4346894d0c46166a05cc97b01722e721c8c94701e50cde21d805a8173143421d84d908d22e542b783ad066e26142ca80b900a616321adc39b0bc10cf643481c6866f07f42e98949115e298216ec83105690b2615185168563161c20e82b085671a843ae429d8ec614f2122c9ad0679090e13482a9056508de5b187c484470cb44778677078d07961838a15039d052e0b0814a826721ac405405b8a1a0c644bd84d909c21ccc1c5856f0c9e03040fd8347133a161c18880c900b600cc4bc858b04be0a7439b82ed026603840f241e18716076406481d90dbe0c4402d862510fa00ca00cc3190031027e076809e83bb2e943c78b31098d01be1fb806f039905a611a8243044d047e5ab8446818307dc4cc409f81d6087a04dc1c70852266203acba50f322262029c24504760fa200cc019172900fe0f081cc8033026c16e8019174a252c5ab8283059e0b2401f8a31087e115c22c844703fa09841f483f700a6088c5cb803901820bec19b81c6807f026c00c82dd05920b3c5d2894b16ae0a0c0ee8999013e006416e809b174a252c5ab8283059216a421482cf133203240e3808700ea00fc1c98236813f2e5c02e82a3007203040e3809f023e049417d83f704c205a43cc82aa866f027c08f4223929608da0eec1fd085d00fe5d2894b16ae0a0c04381d5059e0b64348832f0a52111c2bf880706ba202c44483c5135e26ac0ee83fd07ee000c01f88c911960e4418341dd844604cc54f8a9d149501d600c8ba512962d5c1ef857f073e0b7400c8ba512962d5c04d82c90b5210a41678bff1332071c0ea82d90d220cbc28e8447100e0d74405807503ba11fc370847502c228245d283c5135626bc4448b5712960d6a03aca0907fa2d5c4a58337014201d41fb8003007e232446583910e390e7e16e809b00322e944a58b5705060b3c16485a90852266406481c7010e0e4c1cf43df945614a21cfc94b046d0e4e1f884e70e460fda1c8c62106ed0d6e54f8a9d0a72218c0878a7f02da1c7216dc69514020b6a19ec9a9060e180c1f042db87be17aa141cba50f1e226a11bc4dd0a060d720eecba51296211a04dcb9505ba00645d2894b0a1a07745cb805d0546105404d811701220e7c16d809f050507765608019174a0cf45ab82d9174a1e843d189851296) (q (ReplayFast.packedGroup 6 0x15aa36ec8a70d1d16ce3e885dd1dd20e6c2d941db83b61d7236dc1fb17391b3e6e687468d9738fc40045a783f638fc2d34407812a101a363ca2b0a0d1afe7108e368d673b7426588668d4b27f434d452d95ba234a14fc307053e073a0b4c52d1749054e3a5815302d11a4e085891c8cf7073c33d86690fb519f60b786328ce3076c3bb8b988ccb2e943d0818c8cbf2c945a485268cb72b74551465796ca2d5c2ca46519472055c0b4456d8afe15b4270464b96ca2d6c2ca43398f1628bc19c447f974a28ac23f45379732207437540ff925603fa13ac6e90a6d09c613a82708c8b28ac0fd81fd0319005e0ab80170db215bc0384077907601da2c9c593028e12fa24ac435092a11d2138c4d50fa62e7400182710399184e5cd86130ec60bf231aca0911161b044cd832d0cda1e2419b462b952e20822afc67b060e157c0e744fb945a13ea313c05f00ae015412c8b9a8c4702144e346218cd226bc4d3460b96c6222c53a447383f60fa221cc155087211ca2fac65f06590d465ce8b9b06a219a45b186fd125e1aec0e78629110629fa2f5c32f031916b6572842d13250b461fc808e82b7056c16845a980e207ca2d2c3210329166e22783108b331bf41594591924e1b3a14dc01905362e622c7c0c50f5516365158adb1545162e5158adb154515460fe85508a5b2d5c23f8c450a5915462a8852c876718741d9458583fa1e3c2a14581917229a2168c1cd081a0b422bbcb6516c60ed45ce426585b209922b4c0191731158e5cd861f15d60cea047cb9505f6023c0e64543851a1cba2a0cba5014e10ba29cc1970e9114a63de83851731112606c80d70eaa11245cb452587a21bfc5ce42ab8ade0aac5d2452383961864322428b8516375c06387f11b6236bc5f78dd8848b09145cc415981660562129c253174514764a68a1284371054505888b06910296052821a82671fa409940f1819e03c20e2c94703890b8e59f82e2878f02c41e34305887628c456e89c281db251c076421384262e5a051c44b01450a6e182829a8a2f19445d1450d94462e8a02cc0591745140e57486ca8a0325b45cf44fb92922932279c94b14b913865d2853118c2149226dc85517390eae1d58b9e898f2c745d24389973a0e242c941e1845a0782060c43f0181131618d86a4895b13145cf44a792ae140a18ec31d10d112964268ba486eb253431a420184023d02149c3750525127631388c488ff22745d2447b803e006c01f4471804a008401f446995b6264a22fc57f165e274c404445d95b615da04cc9811745011e23a8047036101f647b8b9e80570264015807c88b3182c5cc445794362272223c64b173d107e5b1873485d32304174441d966a2ce45d842cb898e2e92150c57b05960a82004c8430011104e21d864e88073ee47d7871b1f7a3f4c3bc42d185a213ca1f8c15f0af623ac42f42019e860ef410043eb832e2e62023c0470e7d0f8657289e887bf18745728348878f2b6c4a140f3928e03ca1e2cadb10b226ea1d5c4f118860af21cfcb99051a057c0c18beb0351085e10b8aa6872728c421d8adb0ee9037636880dd0ce90a4e14988c480eb2e944ae807518ce1f221c8cadb0b310dd63a3851511890d6627d85010d850cf65178add07550cde575898e86672b7451587fc862f2bac48342ff8f420bfa099c13309fd0bce3e5803e85db20ac1d2408f811e03da164c31706790abe27282ba8113022407b42a99066210c15a41598df21ad2037c28d07ee01bc0ac83e88543057c209421798d22a92084c1091276085a149c5c7173637146e684da850f381c3ea8e230e1109f6575885284d727f445d888b1225090e210835880db15d40364133932a171c6e687471c1212742b4813284671e244f34227916e3f22112c5411731088e04380b88437071c18f895a84232e5c69f87550fdd07ce219840d0dc1026e1fa809a83db3b1c0c741e788062e5201fcdd71bb207b45cc85151736079c01f41e181421acc08a41d1974a1e643bd41a5974a2574217416b914e2b6c0b5418d974a2d5c4a2418383062e620c0cb99051a1d6a0bac88b06e905ae4458a091225052e1c088f2826b34b45ca8b971a7e1d543f54133932a171c6e6874709a20f5441a8dff094a0abc4ec89ce825307f415e411f8c061f32089c63909d61362087c1750d25006618c801882131aac49e821681db229449840e584c201ba070c4e10b5a0a4c08440b982be200a00cc01906622e9204fcba5065e047a00ccb950031016e0ab83e8803302e42b7805b172e01744bd801903fa10ec28685b5018a105439984d909c2279445880e1017216d44bd850d0876136427189e51586016c5cb805d00320e3c04f86990f7503865ce8119128e049c09489fd13be1a64070855d0ac6161c5d740b980b62e5c02e897b087616d40628415136a02e44bd805b172e273456084150b6a031428d805d00321e043cb898501da00643cb85b50f02261421d8ac100b62e5c20a80c50a36193c1c78807026a245444580df031a08dc07240ed813e17fc31b88ff0ce902e60878b9c813f1e5c3c08985071e02e4432809f062103961bb81ce80b70e444bd801903fa10ec28685b5071a0e2c32784d91586016c40e87830f161e345ce80c303a617fc0e3814b0a6d016e286843b12f616d426c84e115861ccc1c5838d071e00640fe856f01ca) (ReplayFast.packedGroup 6 0x16d43d28b9d0fce1d7c13686f3100a05f23f3c9fd1746251c1838423068d05f61a3857102fa24d23d2c42716c61a6a38dc84b0f4a1c6a316c3d10c591f7e70e87d987a225ba3e9cdff0a611f464a383a2823f2e6456388bf0d42047c0e7433383362e640cf8b9b06662e920c6ca31031909ae56d826a8cd73b4433547cd8496093c08a47c5851a057c27283b9832e06d2066c0cd077114be56c8b5d0a5d102e04a840a8b570c7c2d547399732207439c47c383ce0f9220fca09083d1dce3b987770291127e769849e85bf1394096408b81160b7a09bcaeb137d03fe5cb861f01fe04da3e0ce3f10011ef627585d88f77167c2578db08f73145453185a28f6b1b9c11147359b861cd23c8c84b0e361e263f28ee48ef72e5c20a87d68ef3246c39340d1972e034444346c9845a09ba315ca750c561f622cfc59f0e8e1e4436486ea8eef282c60883e4861f0c3c188477393fa05223b5cb650b1229f2298c90112de13fc1e8875689571d1c3be820e814f029c0b4437d89560df429847678af623c23aec667134509d65cc8ac704e91d6e2f587d484eb17fc13a475992be0e122a2c5550a891d5e70985a28987387426142338466072a107c20f0e8e1e443648a628e6b1c8c6e68791095e1cbe6d88a628c9b171c3408db10a2a19346d7444b8b9a112a396c5a10bd6173c3ea872e85731c8c15c471b9e02280a37fcf011409177e78085de8dd33bfc502417b8fce05ea371c7e71dd519f63e8817a8cd71f4477544ff9c6a13fa145c28b1c15181e1458e0c80170a2c00540c7818e382a2f5c0c71c191686063800a8a5314a42d045c78a5238222cfc9950b3d16564ca85c6841f083c2cf4523958e1ba2044c0d70dc5005600a808882e705cc5cd451d8bd62e92170c7970f2a0b8203bc077173d056605f8522817702ec0ac4277914a14720ceca3504ed053e0ce814e8afb15f45cd43d5833216520b8c17107a9115e22b8ba4839307245d24469943211a2078c0bd01e107460e88ba48aaf19a42ab45518cd61e5c30344fb83ee19f21ffca310aa1005e0078016879b22bc27d43c781660f1a07fc3ff01fd034e45289e501a60f32149ce3f132a171c0638b971a7e1bec3aa82930dfe1cb44b4878310021c6c39a85290fe636c23a5c60311c2237412947498f1a1e2c4c246e98dd218a443c8b3f149d1d0e45287b88e7f2b0410b46e38d421b8c39e472d8dfe1cb213acb99103a09d239acdc517362e5c69f875513a1112e2e7844a8e5b25a439688008c63229c318472f900225a2225c44b12d11cb670687d48e572e7470a83d10ba11c8e10785c68e37383470482848a73111429c4717973a38541e886be8e132e7470984d50d7d1bfe0058e0d0b9d074651581d08df72e5c69f875505711be61458dff0016382c2e746ef97460e02373c57f0ade131a36dc58704bd0fae00c83ea8ac72e6c42085628ae315c45cc440b972a102c07a4145935e051407c42778df209da176c2ed17291b56272863909b11a4e1fb847285db0bb4198464f941624ca0d9c833036513e61fe830d07c90bb64b38b5709f228ac176856f1732139421d83811746203c09686e1015225cc5cc828d02be139421d8181008e005c18845698c9e15a20a4c69302910e1e5cd8aeb070e09b40e74573812615cc36a42ed94362b6c4538aaf157109a61348a0b05d91b560ff88088887110c10444bf8df612fa13fc2fb01c609fa27cca2b15b613e234fcb9b15ba0cea34ec015001a1b64111459981160fa2180c44f008d0abe575883b0b31044e5cd8aeb05c100be21d8b99005e0abc1808112889f02a423741dd8b6a07720b1c2f70781053e0a78163089e10c2160c15d07ee0b02044cb95019202220c3ca1d13ce061c36a46938d26244a2abc6590fc226bc2ab458f8b1e2e52326c721173505be0bb817102de04bc5ce45b1924e294a027cb6501f100ee01d804f0231159e4b38ba4893b1c3c46f87e50b61070e23d877f0b6d05ce56e8172838300d40e341b78ace12720d9c1c3038206dc0d987611206001a2edc8ab06320cb434145d9861a16d426c45a7918e235448b4595889e1d2a197c32f174915f61c38c3b0af915563f682671739147e5d2894b05050996272826480a30494028812081f7049401e80fa87532d6c1d4430387fa0c0c4da44d1824622ca257cb9b1b861454367444b850e200216ecb9d071220fc16e426588760992224cadd155d0f560bb84af07cd0e1644588288627112c18941c98ade10d42ca417b8bb2176c3f28ee8826f147c5cb41079b6207245cb8d3d041e23142d38b95026e1b6c0e48d3d041e23142d38b9f0dce041c5cb884103fa0af209bcdff03f6381c71f8b9d1c26387427f8e330e5a227c09b8d2d0a51041e0bd81c91a7a083c6d888c50b4e1b9c5cc8b9f172a34b408384d11b860e146aa8b9710821a3434e8691098a1b640008b9f03fa1554295417b839234f41078db1118a169c3738b99173e2e546968385172e14044538ae50c3e3554224884103fa1a3434e86910d3e0d2442d832d08da1bc43ed875d02f6297c44286b48393193469f820f118a0f545ca8d3f0b4e1d540e443d59b62193469f820f118a169c5cc872106a60f5219bc88b066d19364ca88c50b4e1b9c0fe81fb0c991bae4ca84d08aab07ec3d8892c899f155416c84ce8dbf1314188456b914e))))) (q (q (q (ReplayFast.packedGroup 6 0x2d5c4794195851a057c04680fc80c706541048b9900c61fb210eca0902e9018e031874711162b6c50483c7114e1fa42c882910dba1d744a742098e8e087400c820900c508763a38063032a28241e384f302d62b043f4861503f615bc1c98291060e0e3c211855c84132b0437f41f1808a090a0cac0630e8e1c2c5ce4131903e2af429a40dd914e11b40e740c1940e210c297406381ba018c3f688a7018103f60fd856f0455039e39f861b0351030603187471732006439f406398222e5c06e8063018216944be40c19a5a037403180c101ce2b0c1cf803712f9039e69f87230df612ac5cb8755018236c42e38fd90bd611a406e806303260a5c7638e3f15b6132c4538edd0e8e13cc80285a109a63d5c7d385b1155a28c43a48f1707a212941a3894f1f722d94796813081833f6469f87230df612ac5cb846901ba018c0c982971d8e38fc4458adb0996229c76e874709e6401415180c509a63d5c7d38ac1072616c43a48f17094a0d1c4a78fb916ca3cb44be8055032a09a41e481250f9a09c2031cb991582229c1c8881d11162b6c3a384f3172e037415180c501fa0ed40608b6500c6253c1c6838b0622029402a804504d20ddc073877281fb03f47dc8d3f1b5e083c5cb87551a5a171c06e874709e611a45cc8ac10726229c1c887491e2e1c8c2f5881d15b6132c76e90050b4203142698f571f4e3f643ba83d1068e253c5b28f2d071a38fc0f88b9915820e4c1fe8209049507c676385b1026304c449c821c81fb1d1c27984a501bb11a47d38f57172e03f41c08f171c2634fc39185a1173a13542e882dd1d8e07c46d8820f0bd61c242eb80dd1c7e200433e839b0e8e134c3aa87210bea1da421585e310ea3b4427982571a5a091212bc3811e2e104c7ec90051eae3e9c4618f211e763d3c44b882f0e623eb412b8f4b1e5a3cd2122ce3f173a2d8c3c18e13056e122c6e240fd9c2634fc39185a1173a13542e882dd1d8e07c46d8820f0bd61c242eb84cb1dba17744458adb114e0374390874709e640145b184d31eae11a47d382451e5a0b445cb85a501f90b467dc8d2d06a61f043d889891da20b3435985e105a221d479c8f4f112e20bc7e085f307023c5c7908f351e96095c45084031f9216f42dc81ed0f1237143cf86fd0ce619a431542459c2634fc39185a1173a13542e882dd1d8e07c46d8820f0bd61c242eb84cb1dba177406e874709e6134c7ab84691f4e3f641a987c10f62262476882cd0d660b442f18875200a3d5c7d383811e2e3c8479d8f4f112e20bc3988fad04ae3d2c7968f3483e303743a382dd172e07c400c88a70e7d07c65ce874716c611a44538adb11161cfc2d289b901fa0b5c408894e81fb0c4c18840dd8e8e0b745cc80dd0032229c39f40dd97322e743a381f1103a1e0c295883f129e2b041e68b9d16c6037407e83770cde1e1206ecac1111608dc56d88a7079a2d8c122832d01b917d669685c688db0cb433b42dd8c1a2e5c4e688a707fa2e743c180c50e8e07c439f8b6311160c342fa894f0d06266c4d2813d08da24943e382dc861f2e745b1830e9023229c56d8ac10b62222c11b83cd16c60cb418380dc8f0b17fc3c240dd933e0374337878484972e64560888b15b6229c2fa87730d06236c1bb4209864e0cac1048308820b0cb422881050da108fe125823f0ab91d1e5d1838085730ae43a346ff903a1bfa403c39b0bc51ec639086811c7e1da23bbca09069117d64fe8776827b2e745b1813d0be9084e02f82128f132e5c3aa8d3f1c7e0ada109cb970d2a084a3a4cba507011cae005872a88b73b1c76e84cb08b51bfe2568749042d1ba6392877f100d0b4637487890dfd0086011802100362e5406282d0891720ec24587b10a551c665728718901f0cb44de81ce90133b7448c880883433b4c77281a090172e8c18386529013212c265480791f600fa187c13d03c203f2077c10b01de239214bc30f052d06e60dc8838900b141422287bc8a3722ac28d48038d8609a23accb630cde1d62003c81910621f7400346538ca625343c347fd905a03b23dec1970f79176621a897b0a0a138c2ec4533974a2d5c29947f98b26073a3fbc9010fb1127624e8f208fe73734255413d973a2d8c09e416d82da24da3efc78f174916ce70a87df173905e64458adb14fa05e41394271891216ca098cfa71e5a3c5c2ca859f0eb62004396867d0736178443a8e151f7216cc13884891c3a04c42e347ed898a25f22d9c75b0e5a20042d94413863216d4209409d972e031404e479195b6235a38dcf191095132638786fe8967074c0b38b968923246438d442b9da21e42138cfb91e2e3e9c796898910963ce47a78491112e1c3c4178ee509923b447e48fcb12de12cc54a8270820b0414077842a8fbf1a043ef47eb8d022402360c6c112c5130e70384c28fd30dd406147918dc61e423f3ce3f0fb11de62d1877888b32b6c42b409d972e027409183a486830d045cb80c517290d06016803103522e641a08b9908b2139456188a7042d0d065cd84e515ca0102018c03100920462020cac3068100b60168041023106065cc81c70c720602248cba31e2e134c7908490896b2e7470a83d109690cce1768b9e82fb05f41998b9f05d905f651f8b9f0336067c0be83328f4b15bc072417d9746251c4f2843b17362e644528aeb0e8627f444582ed123e) (ReplayFast.packedGroup 6 0x2e7c1768a3e81132e7c18782550b6a0c641c08ba309e610ec2528973173e018c5cd80891746279409888b109ca251c26c813b05b202641548ab30d72060a044cba3079a2e7c458881d06722b044168559088e094431b85ff0e82022439e87a70cd909565cf806304aa2e6a115c22b0fca212a12acb9f173220744588ac10ffe21645168255088d0ac62d7850905610cce6e186a317350c3e5cf8063173620cc4458259114a27f41b38923124a0ccc4218617061d0cce51f8332861f2e8c4f289470a52075c18741338bca1c4c099409797362b942c0809683531794099c5ef0265065602180c507fa0a34266856f09a2163c0d482cf0c4611d2099c271020500fe5cf80631b862e5c3aa8d3f1c7e04cc23d8195007d0426084848286cb12741b285c888172e8c18381cf0f0e001417d840a89032e6c56e81d30b861d320d7cb9b173a1bf456e8729035d068e21183b305ed06265b1888b15ca244c1b381890c3a068c33783d90a5906ce22881cf0d6e27c41ed4147828e06cc0eb413d941627f427c40f197461e0c57586fd16c6222c3cf8389027a136c07887dd0fc60d9c33d845113ee281c4cb8a8b03ae12041d146b3972e073c407800500be291a354c87f0e9d0d465cd8aeb14320d42351cb991b5e1ee227ece15173a13f43ec466d8cda2e8a344c57d1159172e48885ca853b2e6430187630d120a72340ca6309fd0c06272815f06021b820adc1250246056a14ec29d173119de1ae86c285c72864171429d8c060a72336c9e50fa1197e5cd8add0c1103ce4fe88a513ca03cc4458aeb123e1ada329cdc317361d7c69683dd042106be0d783d886e32e6c41b83708c6b2e6c57586090c6913f639a8dc317362e646d7851514c613f2326c4d314b118864028b988383070405245eb9dba24642f541c392de070c27f43ed87da3e9a005c62100151906145800a8c57181c0054621873a181a30dc41b0c0d13fe3f587d909fd140e71f87e709ff1d5c27f44cf802e07321dec897099d0e464ff850285df1a9c1c88f411e860ef479a89cb05de1de42e440ff972e282407f44cf85d6133a2f5c5df099505e60bc814887bb0f745cd44cf8bd6133a24ec49f0939133e7d3861a850b134c142430b97460c2c18384ce8c370f2424882970c36040a0d0cedd03410afe7d382be83b7076c1f342bf8792124414b82bf0c3709c42f1827906da3ee438945f58d5217d2304c485185209b22fac6a3066917ce572892a896f3d5c25b888e8bdf3f3424645eb911e17c414b810304e20fb42f1418b9bfe062c1224355974a02cc1aa439d8b2a0e74209441b8e6a1c8c3f942e785ce3ebc20d42d19fa60b42149cfd3052509e67e98278891b3f4c24645e59fa20a4a2f1cfd104f117867d78fbc878f3b4c37142979fb20a5a16ecfd905b90b3616683c687370e6c1e345df859a17822edc2cd0bc50a162ef85e28413082414245d18d020a12245c70f1e45062e245818a813f027c5d24531891614c200ec025003915de5ab85768b9f18245ca448b8572193216ac2d509151736225848a8b97243c1f345c79296288459688248b43197c5d242b98572104a2aaca070b4114fe37a8b63150e2b6c50c87448a631f4c3908244898f2e945ab8a1b165a252c2634525865a0cda1bcc3790435136e5ce86690fc2136a171ca8705c508ce29f8232886315543884235846a10c2277c3190ee112a6336821c837f282c20a814880d306fc03443a987522e721aec4ef08de11d405484a90399027e1ae809e892b2e740e588650dee0e22169c4ef092909166ff8daf0b3e381c5cc824505a625bc3e58dff0a6225bc29286e8823b07f40fd842e80cf167408e806b00ce087a2d4c15f0b51012602481a88b8b0f642834355816e1e741aa437b86f62e922e1c05f08c116fe45387188b63061c5cd883b14320b841a845398e0e1fe2297c57d0d35107e5cd89dd147a0f620d0c1a11e41100e7d784028317062c20f87f70eda091220fc7d90317384c70e8b9d12de062c29844138b2a1eea1e7c6070fa903ce4a38b6301e50e761ce859e84f33f642e141a5914e1c0a079c88b13fa1882031c1a500c6107c07941a58a5e09e420f8063034a2e5c1e78adb0a5228bc3fd43cf973216944be430f85220e8a13ccb9d16c6107c03182790f0606945cb852f128e03142d88b9909ca104c13589fd11162b6c02f86210b7e16d429c83cf061e176a2dfc3cd147614a22d8cb9d00c6107c3a985288b4320fc3204591974a2d2428f4535919a094a297c063083e22ec22c8529879a1ff226ac22d0a5512ae5cb80c50ef506965d2878f0349107e0318ba3083e1e3c0d28380883f2e8c51f43a19116107a1cec77d0d9d0ae6107877d05710aee1d0839d057512462f883d506da3ee21e4cfad0791122e76e85dd099511b62df8fce872f0e5c2f74403872e3f0a1eac82f0bdd0f264178fc2878f3ce42f243919e723d421bec5cd0ba1002e00585ce86d317342e742dda0061712168d00306d10b0680185ca852f40142e24293a00a0da2138d0050b9509a61be8ba481ff03fc5cd401d803a0b020a9c1f702a5029e0538ba48113036c04442578ca62e8a0c6c43b03190106272804084970a4c5cf40158026005205dc0b70175053e0ff814e848b0824294424383fe0f52115c491101108262cf85c680c7018c5d28a2b0f1e)) (q (ReplayFast.packedGroup 6 0x2e7441d869b005e1e5c337810e805f1bc406b8ba5173e20ec017861d07ce0acc310402f974a0e045d18b9f005e10b4119402f974a0e045d1838d07160e3c2da8b9f005e03ec0e44139914e2e8c5b28b9f11161a0c1d9817502f2269446788d5124a0f6409f81390282156415e83fb034e0aa209eca09082e04f212cc5c903ed06565ca8b9909ea057c0ca41ad8dde0a8412c827703590a862328061172e0e341938c1107fa031445383e514161a0c46c8216851f16543ad87170826031c0318dfe84e7199c19a4265833618445ce8a2b172a2d5c4a5811d0dce0982110c299173e21842e98877172e106420882d3175d04b65cc80a90259084e262897c841b199c4d780f883ef3cb4269850a83e72e6401e839e838b2e6412a856f15860e7c01b8441120a1c342e788168333018c05182550b5502ee56381c4802f15bc21d8017173206640c6402f8ade2e5405d802e838b180c1b1419b973e0bb20c6cb9517320a34180408981122e520b9c0bf0a42072a009c00d00260c42069c0d3172d05a65d2808f07022e8c0764153972e26744c340fb8bb20f6413940f5974626ac243405b83ee016a072c5bb05d1034e092880c811f00745cc808f15b61fea047c859173d01d62da838108162e8a00ecb9f011e2e9400e8b970d2a039403a8b9b172a034c24d81410b0a0b6c5d140d38f4212f2047cb95011200745cb8695011e07f42a18ba30389023e03a8b9b003a126c5cb401d803a2e9407d801d07a6034c2bf80f5011e2e545d28089051a2e740fd8153172a03143a6831d00be09aa0a9c3110b36054c2ae40fb97460e02047c01d174a0394619866900ea2e6c41d8b950716023c069857f07a61bf407d805f0d0d03ee09483110b361b641218add0aba123c50c84f681eb00745d28972811f2e5400e8ba5011210ec128807502be26e4069857f051a258407283c30716023c07a84d681a72e5400e8ba501120a344b080e500ea034c21d82df05b20e2c07a87050bf503d60448255173607ec0ff8b9d030220ec61983b681a701d45cd80ed04ee1a642d6409f84c6023422f408f807a04942c7401d811e007407682770d32129c04f408f803a2e5406280e507a601d45cd85b507860e2c1c6854f011e034c00e854f0a76154c4b98b9501120a344b089e501ea14ec2a98b9501120a34203815f044103d612884e502be099438289b7008e22c456d87b315822c1455740d3973a20ec3cc866f0bee17a44dc86d502e605a41d7401d97460e0400e80e50cde1e6403a8b9b0bee147200ecb95018a0a345d183f9012603ec5ce896101a603d40c6801c81a72e8c5ca828d01260fc45ce401d972a0a3406982a1003a07320c6c78f165e0b2a00ec2a5085200720a7c15f0ecd03960728ba512ba2d5c1c241298336032c3a640e581ca16d42bb40e592c20e12047c4e9051d012e065804a80eb2e54031828d032e01d45d2845d02be13942b7843b036a07e44fe808f0622053c267408f81ca2e745ca83210b4a084c312407580ea1a6434b80e5173a0bb44ae820d0f9101d65ca8129172e03140728b9d0f322d6c031828d011e03945ce818d01ca2e7403a8380831b171c5d1408f82be13940c682ab077207e4370895d051a1d0c07689ed1746023c049808a825303945ce8799107a0ea45ad8b9500c60a34155812900ea101c38285528253018c14684e502be0ee40c6869503f20a0409483e881cb03940fd8645174903960318b9508d203940af87670ade15fc5d1894708fd03965ca8063051a034c0af84e5077203920b4cb95024a048c1ac857503e5034e227843b173e28c4332844f02d205f45ca8321087a10fc064874d173e10ec5d281d3172a189c0c68b970b0a034c5d1444f84a207e42bf857b1746251c23f41f989ca057c22786e082d32e54518843b07ea2e940fc8b5712ba05a43da42b9972e34fc3aa82b885e31c845cc877f1bb2375c33884b10dd20cb40f3808d05e219d222fc4e7043e15fc0fe852688a7085c221c47d0e190f8e1838b970d3603e450583e2886319d428d88e482b326143308158866b26a44fc8334881710ec18c8569173d0ec656e845284cf099c2188b9c86e318a435081cf0de61512195cb9b0ec603bc17e41518d6e03540a881cf153215f20d9c84f060e2e6c44586fd046e0ec41b885cb13ee281c0d9432786120cac193844287c7028433483e30f9d07265cd837b03922e745b2883b0e7614ba1dbcb9b15ca1cec2be86a482ff2e740e588650cde05fc5d183070cde03e4325857f076e145c2054457974a117c22b419f973a0f4470a8dff0e46031c38b819e888f28ac3cc8b5b0295018e0318b948757083c5cd8dc30a2a1a02179c0c7050e1afc17986ce833f083c261404b8642067c025404997320a3401e80490f5503d6046812301e90e465cc84e503050c3e2bd81f284ab15bc34e408381061662128c9b901520b7a031c063173d04ce4e2813283d7204c0c38112829b2e64301853681772e6414680430c7502265cf8063173602245ce883b0f061bf41c480ab07022e8c4a389e517362e7c41d87830a561eb43d786bd0299022605d80ed01120f145cf40bb97461d245cf80631736022436340999462141a044c0991746251c4f28089173e018c5cd8391116204c41e683ab105a21643c58793017614ac03e82b50a9504ee5a581ea8133) (q (ReplayFast.packedGroup 6 0x1fc15281b9071a0ebc4bd838b17463c5c00c8033173e0a945d1838b071a004c03a8b95021e2e5c01c81d90f2a029402280dc80733cb42da807f054a3c5c5d184d30996018c5cf80191dba004c7638e3f1bfe2e540b4810f1a7e1c8c063836906c217741ad8b970eaa0ebc44582370aee01d47ab88a715820c8c0d280c3074e34b4337803901f220044d58519060e116c422853f0dea1a9c7d3889710ea0f540218b9f172a169414681930621010e6d782450e4e0ef42e48fb903ee0cd41e48e1301be06a46e282e680672e7470a83d101360a840cd85870096032c1908fb915822b6c357803311160a8c02a80fb100500ce5cb8d3d14120f043bb87151356017c30a81cf00660e9c0b680450e9a3cb42698edd1d8e37fc1be83610bba0d6c6d780431002116c35388970bce083c33c896f0bda14f437280b281f7222c3bb86b1043902ce7d38ec70e4e0ef42e480bd03ee122409940a383f2073203fc63f15822e540ff816f040607ec5ce8075002607f45cf870b172e0c442d2838b014a01141d780dd0166222c11b88a70646037c6e28b950eaa0e0478b8f2d071a018c6ff8daf0fe2031c5cc84d31c7e3e9c0e883b5075e00641c28edd1eae01fc14a8d2d0b3e0a1c40085cd06b621d41d0888b01f634fc11b8ec708b6091426586a70e4e225c2e481f7079212441de8fb901460aac1b68ac1114e070470981a905e206942db82e680ff38fc42e807f095a34fa03fcb95070a3d5c5cc80191dba10ec1c08f171e5a018c2b78dff1b5e1fc406384d31f4e0ebc20d8a63050e20042e6835b10ea2d8c4458237036a25ec1c68b99172a07441d785d90146141418880a5158201540d2804509aa01fc1bb83b8836b3ee407d845b0d4e225c4e28491077a13fc0e184710e4a1dfc33c83b9047e384a06ecac111160ebc11b88a707a602dc1ec860101b905be5d183808167222c00980750b6a2e5443c81870e16072c5cb8933018a282c1f4838b0cfe029201ccdff0b2a031c5ca828f050e043c15c4013972a05a401c8b970b6a004c5cf8381075e2e8c1d08b9d03f600bc00c829b173213142044039972a00e44e683b3005d01d603a81d308760e2c36c897b062228e450c816e80eb018c0598075115237fc69f8723018e074c71f81f10876018c2b781d3172a0a340cb84e502be07e40da83b30b9e11320f8cb991b5e17fc10782870b9a20045608edd08763e9c5ca81691eae38fc2da80631bfe0e041c683af12f60ecc1c5831117463c5c7968395013628e40b780a3034a19d422d888b09a615dc1ad8b9d1c263ee449c89210d4e08dc43a8679108a225c2f6896f077902d65ca8063051a005c18840b3816a02c40598b9f172a13745cc819703e20e421f7c3af0b360c441d084fb173907160318ab903890b765ca843084272e5410942d18b6a102a0cccb950b6a0662149c5f3173504c64f881308497092c5ca410382060a4c168429782060a5c16e43e993ca1f0a0d9c6bb03650ec61d88b9a82b7056c5ca404980922e5204cc43b01310be63048b9a831714c40c542b185f22252017c02f172904a61908128854f0a9c15843e380c613f20cdc1fb033626721b2c36503410a6614c8b94871f0e3c2b342af915214920a8c3af173e109c0a88669135e2d8c07c42598e4e093e12c8358847715bc37e8b97076a304444589dd146206dc11f823b049e016c18881d307de0f64327811481bf204c0e585110c3a037c15783d3924219d21e1cb9b11ea06ca07dcb95033603ea1decfa71d8e132c39385c903ee04cc0d283a6877319741f143b7811e03b20e8cb9f07160ebc0e843b5875e2e5406283a1172d099e37681f68327018c0c9875104ce119a0c5cdc317361fbc0c542718bda0a5c2f1810384e2040a1d9c1ff06210ebe1c78566875337145cd80630df10b066e28b9b00c637fc14542718582066c138402f833600ba087c19b021d0e560cd802e86630cc45d2426584ca2e920b4c19b02d1054e0cd81528267066c0994355974a20ec3cc85f706aa21221c2c19b02d10dee2238ba486c72d6c5d241a9833606a21acc19b07790a4e0cd8292852f066c14b42bf83360afa1a3c6c717490cd60cd837a847f066c11f4327833628fa186c33117490c062c58ba485ff16145d2419d833a2e92176c3ff17490ba62c68ba4801300245d242df85fe2e9216dc94b17490b5e4a58ba485a71c045d242b3894e2e92155c19b09490aa61988ba4854b066c3cd42a1833625c213bc395174908ce0cd83b483931ab45d241b9833615720dbc19b068d069e5928ba482f325645d2417596a62e920a4c7a3174905064a98ba482731e845d2410f974a0e841c740fb91162e942da813d173e0c341fe81690e1624cc0098b97018a0f941c780fb071e2d8c56d888b0072102418881d9084206fc29f856f09c617640ab82d708e903ee2138b9b15d62d8c34440438fe2031c38b8287074206da017cba5111616d409e8043173200bc5cd8ac107022e8c1c5838f00262b6c1a4805f0a26222c5cc85b5173e229c34188db124a248c2bb809b134a05245ce89ad06ee15544814043974a00bc5cd84eb032e2b6c14680430b6a004c09e888b0692017c28984090f7a0c440dc8632805f2e9407d856f005d03ee21d8ba4805f2e942da855d027a2b945d2838117460e3c5b28b9f114e19cc35481390b12) (ReplayFast.packedGroup 6 0x31400a8ba3114e19cc1838b9f079a03044458f2d09a63d5c0988ae50076017c30e8119130604ac08a88970d4e01e42af8557124221cc0c485610d6627dc54583db173e018c5cd8833172a2e5c08c812b01822b940034115972a018c5cd8061172e0424062803b00be04640918b9f024a1a14095801517460f3430e89830182229c339813115ca045402784650d0a04240318b9b00c234fc39a8723020a02247d38f2d002a2e8c2698f571e2e38fc2658edd0aae1cb42ee835b10ea0f5414b85e3138a0cd47dc41158dba11440e786b313ee2a2c1ed8833000e00545d1804f00c62e6c08481050112018469f87350e4611947d38f2d09a63d5c78b8e3f09963b7439685dd06b621d41ea82970bc6271419a8fb880f3018c5cd80611a7e1cd4082804f002a3c5c71f8b9f1b862e541e78801035a116a003c6fd0d562d8c00383730fb62e64050866f022a107c1188249032100ee0278109020a02240318b9b00c234fc39a8723173e11947d3888b1e5a229c00a8ba309a63d5c5728f171c7e132c76e83e10692027401886590e5a1a9c01685dd112e0d6c2f383d5052e178c4e283351f7100c60318b9b00c234fc39a88a70ce62b9400a8f171c7e2e7c6e186d1013a0f3c400845b11aa233c1d78252805b27dc5058109172a018c5cd8061172e03145cf804f0182229c3398015174604c45728fc91f960e9c2448227152a04940168031007601e441987f500be1b442cb83e7030a29542ea8aa9132e04b646885348213229c5cf8063173602ac078400b80c6370c005410580c62e6c02788a715ca2a9c5598009973e018c5cd87df00fa00545d1889502622b9444980090b420d3c4aa82b504ae1092027c0631736013c5cb8060809f00545d181051126018c5cd8b9f009e1ce40ad8105809e2e640318b9b002a2e8c08288a70ce60ebc084801517462e6421d8ac100c62e6c453867315ca2e7c40e8739172a00bc09e874b09c607f4347834d0cb2058418585a706d617e2084c109002a2e8c0278b99020a018c5cf8b9b15ca0dcc453867302621ce4096804f075e0054082850d002a2e8c59b8b9900c62e6c5cf8739114e19cc1838131103a08cc3df8565034615c40608a26825b15ac0e78451140e27dc1ed410995822e7c09888a700c62e6c5ce883b0f06155413783890eca0422082c0151746018c5cd8b9f009e1ce44538673060e2e645608ae509a63cb45ca8089018a3d5c6e18daf0fe212bc315881d0eaa3c5c71f83af00c203c406086fd1a7e38541e783e310020b5440485eb0d4e225c2f3812d11162e7c5cc881d00c62e6c39c80151746296c538810502d226940a280f90a1a27dc0a3412d9f7204b40d081f7111e17c401c85bd0b7207b427c874b06f104b60318b9b173214546d78e3f1b8634b4251404f825a018c5cf804f05262e6c05581df114e00545d1813115ca2e5406282e30182183c21d813b0da21a0c02f8a0b0232094417d415580c6370c5ca86530e5d04ee492892303760d3c0eb82b50275013e0318b9b025a229c3398b9f002a2e8c0988ae500c2222c07880c102de013c492892303762e8c32c80d9079a2e7c098806317362e540628973071a0e2c1d7850d166e075c272883302e6017c2cb836f0ede061411285d502aa198c18f8481038d05ce21d857f075e0e2c4b98b9502520c4410389e10562195c123824d037e045a027c8a701e200545d18063173619cc1838ae5172a1b444aa805f02520c441d7859b03b2081428680c30562198c027416f80c62e6c5cf80c1002a2e8c1e688a70ce604c457283e10ad6073c228861d13ee260c03e83da81e300545cf806317362e7441d80f0825b00545d18893025a056e00a8ba3112a14341968b9f00c62e6c57288a70ce625544058424825b00545d18895173e1f7c0318b9b0a3e16440ba8ae5114e04c4169807d069e25540e48257131a264448e4103973e018c5cd883b0af100860b98b96802b018c5cd838102de18c40c98015086604b200ac8a7173e018c5cd838115ca05bc5578abd0c6209dc08180410fbe01f45ca83f9001204b42b684e102b6069c00a834f08aa00820c9cb971412018c1c08b9f17361f7c5cb84bd0d1a0ab4420861f08c505be1c088908043008406283f902520dfc17a89650576049407b416b8bbe0b34269871a82d3018c5cd892515ae07a2096c0631736229c5cf889108922af43c987df00fa00240ce888b04d215044fb83de821f2e640318b9b0731040e1c082a91731038615b84a31739037e5ce8e150c5902d605a8b991582229c10b40dd8ae6095436240cb972a2b0c1cf40c790761252040c0810a8e022c3868216816b02d45d18380816b2e7c2b38ba3172a0bfc2174043808603b4052cba3070101fe2b78ae508fa0d14096807e813b283c5cd409b82ae08d402d407f88862a9a03ac075008602245cb81fb0ade01541308295039a13c411680c50c0901d6021808903f615bc02a8261052a0734278822d04d6017c04e405583f61e92025c9ad169e03e2021c04305522e62021c8bb003a0ba2019c263043d004e5ca8013173200cc2d280b508b900ce0098b99172e00cc19083ee8067004c5cc8b9700660fba01cc5e10352040c1f6846d091900ce0098b9717322e54262862500be05aa009c01309962e540b48f571c7e018c5cf85b5111615bc070843b0aee)))) (q (q (ReplayFast.packedGroup 6 0x384c6ff8dc5173a12ec69f8b970eaa3b1c02280b5105a072c088810b091209c44e280e51a5a0b0a01dce3f1c262e740fe80271736018c6ff8dc5016a3d5c22c85d31a7e298c2d189c1093e0d94142864d03ee0d6201acb99042500c65ca8ac3158207ca015cb9d0396219425f402780562e7c05a8027172e0dd456e84b9005602d41e68027172e2b7442b8404805701040138b9f016a00ac1e68021972e210430f856314121374010402b80762e645ce83470ade07ec5ca8223004e2e5c1a38b9f108215bc01d8b9d03f6010456e80b50c3e229c2b1804f037211040e98a09079a0082013cb9f068e00ec020803d172a00ac0038b9d00620c5418d820706ae105423280b51156031456e856f071a009c36981b902ae161c2c1804f0956046408782990069013e4958337043a199c1964035824619da015c465007a00c41a3803b173a2e540fd856f071a00d401381b9068a2e64146875104720d1c01d8b9d03f615bc0dc85830b0e2e540628add016a0a340af82990ea226dc1ae825f0d8608bc208881502420d5c07d402791562e541c9844100560c145618027030500d601d8b9d08ca0d1c1558fb9007a00c4027838d0ade07ec26588ab1eae38fc5ca80c50082049401a8ec71b861cac1b08dff051638545ce83d10d7e200433e80b509a63cb47d38b95141628243eb8d3f1dba1cd44c480df02d61c9c43a84c90d4e225c4e285f1052e09e438981f70b92122c78b806503d900d601a8b65016a0f34445804115ba01cc0508069108224ac30f8667055e12a4230406991162d9419e800300820d1c01d8b9d15ba02d45ca84ab0652068c02f8307074a1bcc0b686c8806b06e41c9844100560c145618035030501962a18333138100f605a83c501d900c602780b509a63cb41a28db1173200ec5ce834705563ee40fd83d11eae38fc0208dc30e5638545ca8ec709960d840328347068a2e544e48415114e2e640af8b95051a0d1c2b7804100762e7456e803d0062114c1a080fd011a03ac0e6808501cd019676e800700c217746ff85431a7e3c5c39a8a63033e116c1ad867901be0bbc12c404f868e2e544e681ac8097229c1f04041868e00ec5ce806303f62e54232800b0686229c5cc8ac30ade07cc03f806e807702d401d8611173d00fe041844c807b114c054825c80772e541a28b9900760a3405a870b172e03145cf883b0dfa2b7401f803b00c62e7c01e8812807f00fc5188a1907b2002430e80410ade057c30581db03e611d40d88497043606f4034403f96c61bf456e83bb025e1d14235878114522904004403b973e28f401d803d0aaa02d4098850106861714559888b173e018c5cd81430f1a04fc03e82b513aa03e201ec0b50e162e7c41d8b95055608ea01dcb9f147a204c3c84031973e00c45cc8299013215bc0af8841172a0a3405a8add0cb628b4229825d10ae02a40d581fd0ea201c40dc8083015e07345b2803d035e039c2c381ef03ea188c03283f3081e0bf41ee81e30c3229944d88162806327ac5cf868d0d22171200dc0c717390026031800905562e745cc81990ade00ec5ca828d02be0f34018801b004602342ce8071043e01b40fe827b00d6229c22c8221172900c65cc8009086a15bc01888a70332085a004c03b1732018c5ca828d007e07f402580090b52224c2bf847e809700ec5ca8063173200fc0fe889308fe012c2bf8222809700ec5ca8063173e2e6401f833f029207f409c8985173a26dc449847f042e030c2bf803103a610da01fc03b112610ba01dcb9900c62e54146815f174602d404983f10af60fe4004830f173a16741da85c080632e54561870d03e6103200acb99032e0632005cadb06bd00263e28b94800f001c00485b5173e002400380151746224c0ee400980c62e7c5cd800913d61a3434887908013018c5cd88a715ca2a9c559800900c62e6c5cf88a7006200545d184d301123d5c71f806317360d146d88b95172e1d546968dc30016181c69f82091002132c76e824b0bba2e6457285bf0082229c23e8f17032a0aac03f8ec708b63ee401f8f2d0e4e0e6c353824e806302ac078402d83ee0d62005c0631b860e72003cb9f002a2e8c09880631736229c5728e3f00c2222c0608d3f0e6a001c06b80db0d9a1bcc148860f02760554341813713ee030c17b800b0b66040c337804a80172e7c02784651f4e04140448f57002a3c5c7968ba309a6002c71f80631736018469f8735000e1b346e1861b15ca1bcc0aa85d110020b541ad8875172e2e540ef8109018a229c3078131018204ec3418a0b0da2017c08c82fb02460494148888b026e030c0ea867301ae0e9c39c84cb1dba20243538897057e0f540fb82970b92178c39389c51d8e3ee41fe84f5059e10341f284390611001e4458015000e282c0318b9b114e0d9c01d80151746018c5cd804f114e19cc183810900c234fc39a8723173e11947d3888b1e5a134c08280891eae3c5c71f84cb1dba2d942c4833d1f72068c0168105002a2e8c08480631736229c33983070b12222c5b2833d034627dc5058b9500c22e5c06283cd173e03040988ae500be18744c180c305ee267c0f08663027e11440e7855b10320f6a016c3e1013a00c439686a70bba225c1ad85e7138a09c432c802c807719cc0848105036e0e4c1d7812c800f04240828089172a018c5cd8061172e) (q (ReplayFast.packedGroup 6 0x16d45cf80131736008421d8381174615bc1288b9911162bac2bb804b003e0a845ce883b0dfa0e1c29c823712920b8200fc01317362e7c7dc806b003e008c01086851f4e010c7ab80250402132c71f8041000e37fc0098dc3051610ec1288b991b5e1fc4257828710023b740348d3f075624642e683811e2e20242ed88750bda2e8c0fd8f2d005e1a9c44b80b280d72e74409841e809701040098b9b019e02f430b804a80d301040098b9b00c101062b78021087607e4020406797362e7c4208319172a0e041c5897306222e8c06481d30e9a0dd456d805f0676030a02ec20513c10106009805d00d601740098b9b173e010441d8add041501060098b9900ba2e6c0208add090901060108fa700863d5c2da8b951e5a007c012820100ce0e0478b8e3f0026370c5cc8daf0fe212bc31583031d8e0d841e788010cfa0d6c43a83af014a2e6c28a8b9f000a010470a83811e2e2e5402183af0b6a0c0c7638b99014a1d540098daf0fe212bc5cd85151b863d5c0028e3f03ee01a45cd8b9f1082282401640699a7e298c2d9849d1a5a0382020c041112e1a9c21585b314c634fc5048068808300847d3801f00461a141ea8b9500ce0e2c20a805d0876004c5cd8b9f02662b747dc82e50b12126424981b902ee08f4120820707ce2104020406b973e2e6c5ce883b15ba082a034c8410059019e5cc80a500ba004c5cd8b9f000a2e5c42083af07622824016405d80be2e64010843b00262e6c2da8b950632010c1c0861f121223fc5d18b97018a0c0c20a89c912f20fa420081510c862e7416c82a7023202b4093847703361cda027c879021a2e6c5cc811f0d42180c195882310361524421893f042a250420e89ad09bd01165cc881d023d00b6309829e804300840098b9b173e01140098b9500420e045d18043000a2e7c4e6802d030d011601781fd03f62e7441d835080430e045d18013173616d45ca8879009e2e74010805d009e01140098b9f07022e8c0108b9b000a061c016888b0b6a2e5418e8311048605dc2bb831680bb001c0fd888b15d60aac45386731432278c183843b036e15bc05c894f0ed629142a6402d97362bac5cb88410ac602fc07f402187022e8c0098b9b000a2e7c0108dff167e053439c81cf129e1432010c3811e2e3b1c71f80131746104c6e1804f079e20045cd8b990a2a36bc69686eb0b6610ac31583610cfa007c0128201005a38545ce87a900863d5c265806707022e7c0098ba317362e6443c85b5172a0c6402e888b15d6061c01080c5082a0e3c1f480bb0aee040450c88f90d81019e76e87270b9212d432681ed112e1924175839705560f4476e8b9b0a2a0e0478b8ba31b863d5c71f8b9f172a3ee40c38061096e008469f80390eaa128202ec045009f004c0278b9b055609f2027c013173609f42228b9f10760e045d188790b6a160404b805d09ca019c5cf801307022e8c027406780ce25cc277406789ca2e54062801317362b945cf88a7088a0e045d18023004a007c2da80070ce6095423c828d058a06040ec824303fe05c44a7861d02fd01965cd8aeb0b6101761c08ba300262e7c5cc804f97360eb40f54043811e010a023c08f01d901161558b9c80832e5c02b8116807f2e540438009087e10f41988180807b0c9444988910dcd00de44983250506131c5ca802717320a340af84e5007607e4019846f010e011c31c8090806b023401d4031973e00c45cf814105660d52018c83b15d6009c079801304d9002e10f8bf50451002605a83cd006e02d401a8b9d0c220024013800a805b10ac403400b9c7e2e6c03180b110ca02dc6ff82c11b8a02d45ca8f2d09a634b41ce8287089620042e98b971a7e08443aa818b02f60d6c78b8380801300dc01a8b9d016221945ca8861006e00d45ce8759006e00d45ce80b110ca02dc2e980b5006a2e743088e3f004e0b045cd80631bfe002c10c828710022e543068ec71c2619e45cc87211b62371469f8a630a0600b40138b9b00c62e54005860d1d8e02d401a8b9d0c2238fc1608dff04320a1c4008b990e42384c33c8db11b8a34fc53185030cd63d5c0048b95004e2e6c031800b17320a345cb805d016a00d45ce86110ade057c01b841500ce07542628441114e085c5618ab90062032c3868905038a02a40ff81cd0da6020407589c880133b7423284cb0e4e13242658db1004e37145cd806317321c845ca860d1c7e0024245813503d900260138b9b00123ee405a864d03ee0d62016c3811e2e10ac09a8f57004e2e6c05a8b95093a193444b82eb007a1b7c1898fb9005900f605a818f08ca192415f4035806e00f401a800b173100d60058b95004e2e6c031856f007602540af85fd1e2e132c39082ab1f7238fc05b8dff058202d46d882190c1a0a1c2258ec7100219f479684d306b600d476e845b0a521a9c7ab835904ce25346ff80df09fe15441a9403d806e02d40bc8149085d00ee0af828d11d602e2019c08d006500de4538301004e229c10b8ac104320b045cd80631bfe0a1c5ca8ab9006215bc5cc815f019600dc5618255120a110438680a9051a00fc36580dd1e2e183476381070cd608ac1d485d702f638fc02a8e13173a07f448682d9008a1c840048fb91b623e9c6e280b5007612ec4f28d3f11da298c2d189c1093e0d94142864d058e116471f80271736018c4868b9500aa) (ReplayFast.packedGroup 6 0x602019cb9502be0a344db803303fa27d202cc001066100fe000803e807b000401e4037800200da02bc0010649015600082da80a70004198405180022242027c00105510136000809e8097000422b404780020dea022c00106c5010e000842e80830004263403980021842018c0010a6500be000830c805b00045158ba48057000423f402980020bb2012c00109c1008e00082de80430004165401f80020b5a00ec0010acd006e0008526802f0004197401380022252005c001067d0016000889280071f7c000c001173e0022000c381174600041db8f568003000c1c08ba309a63cb4000800703f600bc78b8e3f1bfe004c6e1828b1736018469f8735050e200422d86a71dba132c763864106c217741ad8aeb002e225c17588a70ce60ebc4b98b991b5e14541d583c314c61c9c25a85c903da07dc2dc85bd0035000e2b7801f07022e8c014801d004a2e6c5cf80030e720014183843b075e2e6418c85b5172a27cc4f789f113922e5c420800b173621045cc881d0e722e8c06c850d005a2cdc50688bd06de03343d38570801707945b28b4b16ba06e41b781fd00160bf200fc005005200945cd8b9f00061ce421d838117460ebc0118017074630bc260830a801717d4323400580522e64001802517362b0414e400380163e9c1c08ba309a63c5c1d7801d004a370c0148daf0fe22e6c5cc85150d9e181c0118f571e5a000400285b51c7e2e7c5ca8dff08e608cc150857708960a1c1fb8053045e08e47dc8801000612ac06f817b06b621d400f8d3d14c612d41e3822b0d4e225c01081f700560c1c575892a80433e9c4e285f1026608341d3401f818a1054028400b87022e8c1d780291732008c00e802517360c640008005173e2e540188b97095627244e68ac7003e002c2bf8b3f0d25002e5d1887903ce2e645cf8b9509be03d436b84ed060e011408f809500420a540054031805200945cd8b99173e0ebc1c08841174600c406b80d9141200b2018cb9f00520ebc1c08b99004a2e6c420861300622e8c01180010b6a2e542b7857708e600840f2403197460dd402c8b9904ea18bc2914029802e25ca011c02300020e045d1801700f605840128b9b000a16d45cf8b950aee253c0ae815f07160c445cc8739019200a440e857104b61d943b0803103ca1c742868273141a075a018cb97082a291a011c01d063200040fd83811746005c03d80050b6a2e542bb856f129e057c1c5831117320324014803107160e3418c8381174616d44a7802517362e7c5ca8415077e2e5c4208add004500c61f28039004a2e6c5cf88410c26197c0184039972e09fc08c403197460c1c38e890b078100ae00085b5172a1274763813d0845009600b8b9f07d62e8c1c0401d864e0072010c0db0dca0dc200ec08900022e7c00b801d17460fac1e583d70b6a08cc5ca856f0aee251c5cc800502fa0c440ec805b04720fdc31a80d2802f10ec1938ba309a63cb400b8001000e07ec0178f171c7e37fc0098dc305162e6c0308d3f0e6a0a1c400845b0d4e3b743208ec706c2132c2ee835b172a2e5c3aa8aeb008e229c7ab8673112e0bac1d780210a2a0f0c06f87270b9207dc00d85bd0b7207b425a8d2d0fdd00865ca8017000e2e64146800103f60e342da838b0ade08cc32881808037100c1558fb90be200e200bc01706320c9c5d185b5173e15a400d8021002e2e7c18c8327174616d42b48b9b10822b740008b9503f615bc119894f071a0e2c04d80238aee03240c088bd05f2143a010c5b506321ccc0008005172a2f541f9840100420c9c5d18319173e16d42b48017003500860cd856f0466161c36d8baf00b60c44144804d00a9006e5cd8b9f0036076419c80671731006e5cf8375079a2e6c420800102ce056430c8b99173610ec56e8327174625cc1c5838d173e2e5434f83e702ee017416484b30621005e18c8001000a16d45ca8b970956031400d807512f227242008733002d006e5cb8b95018a0c642da808f12f227242008733002f16d4000819b172e0a9c20a8b95018a006c2558005002d007e43c81e7017a0354077804e803707ec0004017975e054c08d8057039a059418840018002004c5cd4001973a2d8c5ce801f0e16000400f8b9d173e204c00b83cd173e006c04781d300ed006e18881d90225000600f85b500020c645ce83b5172e10541f483af00462e645608b9f10260e0441d8005172a272401281d30036007c1e6401b803600ac05080d301a20a0407482fb01c6077c0ae80210015009600f8017062207641e68b9f1026044c5ce4023973e204c00f8017173a2e541e6809d00be04a418881d9022500865ce8783053a136c32a401f97460e0200bc01705a2000200bcba3070100061c08ba3173e2e7441d85b5172a004c5758001005e07f44458b9d16c604f403986bb0e0e1a2c1d7400187022e8c2698f171e5a004c6e18b9d0e1634fc30d80071bfe38fc39a85cd06b60014709872305e620045ca8b97018a2bac4458b63173e204c37e8edd107616d400f845b00ca3d5c3538fa7058e225c21d856f0c7a09bc35d861d0042004c31e805f07022e8c0038b950002252445181b317320a3412a8129002e071a010c8650e0e164c29c832d060e0e9c439856114220f544dc8b991b5e0eac1de8fb914ae1ad436e870d0e3e282c16e401f803a00c45cc4005800a))) (q (ReplayFast.packedGroup 4 0x2e640274001800e2e7c0058b95002a2e6c0138053173200040068013087a0fd421480030445004e009800380a62e64000801100062e8a009c00b00a62e6400080111746005401b8b9a800700142bf802a8003000c00980151736210415e86910d1a005c256802500021edc01140018002029a00ac015173200ba00acb9f001200745d180410016018c00e8ba3005a007c5ca8b9f003a2e8c00c802d098a018c00280570dce006c00a401f800a00ca00ec0630021006e5ca8a3100521ed41fa40138036000c0098a3100ae00c40a58ba28037002c5ca8009002610fc21e8a31172e007400f831d059210a400d8222803f014c5cc401b80ae1b9a009c01d0026000c021401380122e5c0098ba3005e2e5400580c5003a0dfc1c18b9900360c7416484290095004e00980531731004e0058b9500260a3400484ab02be014402b8041000a007c0008264803f1b9c02680a28027004c0018055004100465ca814f0015003e0058b9500c62e6401a801480170044027800f173e2e740058045003e2e8c22e8039173a0ed201cc01b1462052a00fcb9d00722e7a00dcb951732057c272828d07f2024c2bd834b009203dc04581f90b3a0732008c009173d003e5cf8b9d001e2e8c023400f973e2e7400f80130016011400d400d972a0034007801100b2) (q (ReplayFast.packedGroup 1 0x1402b805300a20474373800c801f014c5cc400d806e088c21e843f0301001e029800b00022e540018b9f173200f4007803f0075000e0008ba30022) (ReplayFast.packedGroup 0 0x10082000a000cb9f0012001c5cd800f173e002c0018001172a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008800080a000000004001000000000000020084800000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008800080a000000004001000000000000020084800000420000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008800080a000000004001000000000000020084800000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 83, 86, 91, 101, 156, 170, 205, 207, 215, 231, 235, 250] 0x40008800080a000000004001000000000000020084800000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 41 ≠ false
    have hv : Q7.OrbitH7.ext p d 41 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
