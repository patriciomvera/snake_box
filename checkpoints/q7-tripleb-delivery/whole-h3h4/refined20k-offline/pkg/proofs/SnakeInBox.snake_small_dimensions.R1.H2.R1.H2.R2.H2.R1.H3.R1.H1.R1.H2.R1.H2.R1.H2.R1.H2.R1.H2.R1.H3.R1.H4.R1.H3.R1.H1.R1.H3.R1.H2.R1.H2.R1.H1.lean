import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b232463889)) (.fork (leaf 0xc21742d81d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f63d479873)) (.fork (leaf 0x1a224446889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b634c6585b)) (.fork (leaf 0xe21bc3582f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xba15426845)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a233c48851)) (.fork (leaf 0x1ca1b432825) (leaf 0x12b826))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023fc7e881)) (.fork (leaf 0x1c22844f821) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1021e434839) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xb4d62234)) (leaf 0x1f62ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ba3346284d)) (.fork (leaf 0xd619431843) (leaf 0x12789e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1422644a889) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x202384688a1)) (.fork (leaf 0xf21d439835) (leaf 0x11462126a))) (.fork (.fork (leaf 0x104151) (leaf 0x1da394568a5)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee3646b897)) (.fork (leaf 0xda1ac3184b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x12222408809)) (.fork (leaf 0x1d22a452889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15623c45883) (leaf 0x13e84c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x11f80e)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 6 0 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b633c6588b)) (.fork (leaf 0xc217c2d857) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a2644a893) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba3546685d)) (.fork (leaf 0xee1d439863) (leaf 0x134838))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xda1ac32863)) (.fork (leaf 0x1822c4578a9) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1e635c69893)) (.fork (leaf 0x1ce1dc33827) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x5d03a)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e23a4738e5)) (.fork (leaf 0x20220430841) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xbdd742e6)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xd219431825) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023e47a8e9)) (.fork (leaf 0x14227c4d897) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ea1d432855) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1be36c678cb)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23646a8c9)) (.fork (leaf 0xe21b43582d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xea1941a825)) (.fork (leaf 0x17a2c4568a5) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13e2444788b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x121892)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ba1742d81d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1a625449883) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1de1bc3584f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b635469893)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xca13422843) (leaf 0x20238460881)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ce31c53867)) (.fork (leaf 0x1021fc3783f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb8d6a236)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe619c31823) (leaf 0x128820))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e639471863)) (.fork (leaf 0x1ea1d439835) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1f63cc5d8b3)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x130830))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xba1540e815)) (.fork (leaf 0x1762b45588b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1da3345686d)) (.fork (leaf 0x19a2b44688b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x120810)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 2 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da344668c5)) (.fork (leaf 0x1021842f821) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13e2644b893) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe214426849) (leaf 0x17e2bc4f88f)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d21e434867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2402803004003004)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23a473869)) (.fork (leaf 0x15224444809) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x11e80c)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e2344678cd)) (.fork (leaf 0xda1a432845) (leaf 0x12a824))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xee1cc33857) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb0d5a2b2)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1da1b43584d) (leaf 0x106605262))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x720dc1a833)) (.fork (leaf 0x17a2b45288d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023c4778d1)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd0d9a244)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 9 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d232462889)) (.fork (leaf 0xfa1742d84d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f63dc79873)) (.fork (leaf 0x340580a012223846010) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f636c6585b)) (.fork (leaf 0x1de1bc35867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xa213c2684b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ae35469893)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf15db256))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023f460881)) (.fork (leaf 0x16629c51883) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1de39c638a7)) (.fork (leaf 0x104a07) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb6d66234)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe619431823) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ce394718a3)) (.fork (leaf 0xea1cc32855) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x17a2ec568ab)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ae31c4b857)) (.fork (leaf 0xde1ac3182b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762bc568ab) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1da394668ad)) (.fork (leaf 0x1962ac45883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xc758723e)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 6 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1da374668cb)) (.fork (leaf 0xfe17c2d857) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1e61dc39863) (leaf 0x110619430))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023e440879)) (.fork (leaf 0x1822c457831) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba3646a895)) (.fork (leaf 0x1d21a433865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x7506a)) (.fork (leaf 0x1111a5) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1d239c72869)) (.fork (leaf 0x14624c41803) (leaf 0x12be50278))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xbfd782ee)) (leaf 0x3783f0600bd1682b04e03c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xca18c22825) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1d239c718a7)) (.fork (leaf 0xf21dc39837) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f63cc6d8d3)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b23544c859)) (.fork (leaf 0x1da1b435865) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1de39c5786f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xced96242)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(filled h 52 (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 4 4 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x19e3346584b)) (.fork (leaf 0x1ba1742a84d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e638c69873)) (.fork (leaf 0x16626c49883) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021c437869) (leaf 0x10de14266))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822c4578ad) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xca13424845) (leaf 0x87)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x2022043e879) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xbbd702de)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1be3446788f)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ca31452865)) (.fork (leaf 0xfa1d432855) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1be35c678c7)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f23646b859)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb613425843) (leaf 0xba16c0e81b)) (.fork (leaf 0x1762bc5582b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1131ed)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xcad8e240)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 7 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ba3446688d)) (.fork (leaf 0xe619c32863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x110197) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1be35c4f897)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d21a432829) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x11620c05803)) (.fork (leaf 0x15229c52889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23a472869)) (.fork (leaf 0x1922a444809) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc357f2fc)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1a233c64851)) (.fork (leaf 0xea1b432845) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1822844f891) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d239c63867)) (.fork (leaf 0xee19c2b837) (leaf 0x139842))) (.fork (.fork (leaf 0xb215422815) (leaf 0xb2d5e2ba)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfa1b42682d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16224447889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd259d338)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 9 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a232462889)) (.fork (leaf 0xfa1742d855) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1a228448889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f636c6985b)) (.fork (leaf 0xde1ac3384f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xea1942a845)) (.fork (leaf 0x17e2bc558a7) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ca1d432845) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023fc70881)) (.fork (leaf 0x15629451883) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xb5d64234)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1da3746684d)) (.fork (leaf 0x1c61ac32863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1722844c889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1e639c728e3)) (.fork (leaf 0xfa1d439855) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1de39c578a7)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235c4b857)) (.fork (leaf 0xda1ac2582b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa212422809) (leaf 0x15222414809)) (.fork (leaf 0x1d22c454889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15626c45883) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xc658523e)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 6 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x19a32c6288d)) (.fork (leaf 0xc217c2b84f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1aa2d44a893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1e61d439863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xde1ac33863)) (.fork (leaf 0x1622bc54831) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e636c69893)) (.fork (leaf 0xd219c32849) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x6a054)) (.fork (leaf 0x1ca2b452825) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1d239c728c9)) (.fork (leaf 0x14622c41803) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x11d88a)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xea19431845) (leaf 0x1298a2))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1fa3ec798db)) (.fork (leaf 0x13e26c4b88f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xf21dc39867) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1ea3cc6a8d3)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f23646a899)) (.fork (leaf 0xda1ac3284d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x620bc1682b)) (.fork (leaf 0x1622b45282d) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1de39c678af)) (.fork (leaf 0x15e27c4888f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xcdd94242)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b633c668cb)) (.fork (leaf 0xc21742a81d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f63cc69873)) (.fork (leaf 0x16625c49883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x10a16f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xb215c2a853)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x85)) (.fork (leaf 0x16a2b4528a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x2022043f879) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xb9d6c236)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de344678cb)) (.fork (leaf 0xe61ac31823) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21d432835) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1da394668c5)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b235c6a859)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xee15c1b817)) (.fork (leaf 0x1762bc558a3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x19a2b44888d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xc9d8c240)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 2 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 7 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1a23346284d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1de33c5788f)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d21e434865) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d239c54869)) (.fork (leaf 0x15226444809) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc2d7e23c)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1a233c66851)) (.fork (leaf 0x1ca1d434865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1c22844f899) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ee3a473867)) (.fork (leaf 0xee1cc2b837) (leaf 0x11f637270))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xb1d5c2b6)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f63746d89b)) (.fork (leaf 0xfa1b43282d) (leaf 0x107607262))) (.fork (.fork (leaf 0xba14426845) (leaf 0xea1cc1a833)) (.fork (leaf 0x1da2f45688d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023c4748d1)) (.fork (leaf 0x12223c46889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd1d9c244)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 9 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d234464889)) (.fork (leaf 0x1ba1742d84d) (leaf 0x124818))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee3cc69873)) (.fork (leaf 0x13625449883) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1338b6))) (.fork (.fork (leaf 0xde14427847) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b6354698c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023e460881)) (.fork (leaf 0x1662ac51883) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee39c63867)) (.fork (leaf 0x1021fc3b85f) (leaf 0x125643274))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb7d68236)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xd619c31843) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b627c4d893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ea1d439865) (leaf 0x13683c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x17a2ec5a8b3)) (leaf 0x1ea2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c23646b8d5)) (.fork (leaf 0xd618c2582b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd214424809) (leaf 0xda1341680d)) (.fork (leaf 0x15e2b45582b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1da3945686d)) (.fork (leaf 0x15a2444688b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xc7d8830e)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 2 2 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 6 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da3346584d)) (.fork (leaf 0x10aa13) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f23d4798e5)) (.fork (leaf 0x114195) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1e61cc31833) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023fc4087f)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d21c434867) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x103145) (leaf 0x2102202402803004)) (.fork (leaf 0x1171a5) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1f23a4738c9)) (.fork (leaf 0x18628c41803) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xc0d7a2f2)) (leaf 0x1171bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ca19431825) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfe1dc39857) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ea3cc728e3)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be3746d85b)) (.fork (leaf 0xfa1b43582d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1622b41882d)) (.fork (leaf 0x1622b44682d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1de33c5786f)) (.fork (leaf 0x19e27c4788b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x122814)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 4 6 (by decide))⟩,(bitC h 29 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b63346588b)) (.fork (leaf 0x1ba1742a81d) (leaf 0x12589a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e634c59873)) (.fork (leaf 0x1a62cc49883) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1021c437831) (leaf 0x10e615266))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xee1cc2b853)) (.fork (leaf 0x1e22c4578ad) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce1bc33827) (leaf 0x12d82a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x5602c)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x2022043c861) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xbcd722e2)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be33c6584f)) (.fork (leaf 0x10c163) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x112a23)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1d42a835) (leaf 0x13783e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1ee39c6b8c7)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c23646a899)) (.fork (leaf 0xe21b435865) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xda19416825)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23bc738cf)) (.fork (leaf 0x11318d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xcbd9031e)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 7 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da3446684d)) (.fork (leaf 0xce19431823) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1422644b889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023846e8d1)) (.fork (leaf 0xf21d439865) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1f636c5d89b)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235c63897)) (.fork (leaf 0xde1b43584b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x14620c11803)) (.fork (leaf 0x1d22a453889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239454869)) (.fork (leaf 0x13623445883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc4581300)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c234467851)) (.fork (leaf 0xda19422825) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x14227c48821) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1021e43a869) (leaf 0x12163b272))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x11a804)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1be36c6585b)) (.fork (leaf 0xe21bc35867) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x14224446889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x123816)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d232463889)) (.fork (leaf 0xba16c2a84d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x16228448889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f636c6989b)) (.fork (leaf 0xfe1bc35867) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xda19426845)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xea19422825) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023fc78881)) (.fork (leaf 0x14e29451883) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ce38c53867)) (.fork (leaf 0x1021e42c839) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb5563234)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1da3746688d)) (.fork (leaf 0xd619431823) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b22644a889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1d439865) (leaf 0x114621440))) (.fork (.fork (leaf 0x109151) (leaf 0x1ea3945a8a5)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee3646b857)) (.fork (leaf 0xda1ac3182b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1322240c809)) (.fork (leaf 0x1722c454889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19623c45883) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x11f88e)) (leaf 0x2023045e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b633c6584b)) (.fork (leaf 0xc217c2d84f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1aa2644a893) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xea1cc32863)) (.fork (leaf 0x1e22c4578a9) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x6604c)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x12622c41803) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x11d80a)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ca1b432863) (leaf 0x129822))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1be2844f897) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ea1d432835) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1ba36c6a8d3)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235464859)) (.fork (leaf 0xfa1b435865) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622b45288d) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15e2444788b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xcd593242)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x19e334658c3)) (.fork (leaf 0xc21742a84d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f63cc71873)) (.fork (leaf 0x13625c49883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1a233c2884f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b635469853)) (.fork (leaf 0x1ce1bc33863) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xca15422843) (leaf 0x5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x126645274))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb956b236)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe61ac31843) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x13e26c4581b) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e639c718c3)) (.fork (leaf 0xf21d432855) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ba354668c5)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b235c6a899)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1308b0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xea1541a815)) (.fork (leaf 0x1762b45582b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x19a2344580d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x120890)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 2 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [79, 69, 13] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a23346288d)) (.fork (leaf 0x1021842c821) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1be35c6789f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1be33c4f88f)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d21c434865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xce12423843) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1d239c64869)) (.fork (leaf 0x19224444809) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11e88c)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1a233c66891)) (.fork (leaf 0xda1a432825) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x110a1f)) (.fork (leaf 0x1822844f899) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xee1cc33837) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xb155b2b4)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfa1b43284d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17a2b45282d) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023c4768b1)) (.fork (leaf 0x19e27c4780f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xd159b244)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 9 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b234464889)) (.fork (leaf 0xba16c2681d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x12e25449883) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f636c4d85b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x133836))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xba16c2684b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ae35469853)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023e478881)) (.fork (leaf 0x1c629c51883) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ee39c638a7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11b806)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe61ac33863) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17627c4d893) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ce39471863)) (.fork (leaf 0xea1cc32835) (leaf 0x115623444))) (.fork (.fork (leaf 0xae15429813) (leaf 0x17e2ec578ab)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xde1ac2582b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb214424809) (leaf 0xba1340e80d)) (.fork (leaf 0x15e2b45588b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1da3946686d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xc758730c)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 6 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ba3346584d)) (.fork (leaf 0xfe17c2b84f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x10f195) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61cc31853) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023f44087d)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1b235462895)) (.fork (leaf 0xe21a433829) (leaf 0x12e82c))) (.fork (.fork (leaf 0x102145) (leaf 0x79072)) (.fork (leaf 0x1161a5) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1e23a4738c9)) (.fork (leaf 0x18624c41803) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xc05792f0)) (leaf 0x1161bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1ca19431845) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf21dc2b837) (leaf 0x138840))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1d239c728e3)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be3746d8d3)) (.fork (leaf 0xfa1b43584d) (leaf 0x105603262))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2c45682d) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fe3bc678af)) (.fork (leaf 0x15e27c4788b) (leaf 0x140850))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xcf597242)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(filled h 56 (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 4 5 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 8 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b6334658c3)) (.fork (leaf 0xfa1742a81d) (leaf 0x12581a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e638c59873)) (.fork (leaf 0x1a626c49883) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021c437851) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xbe16c2b853)) (.fork (leaf 0x1622bc56891) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce1bc33847) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xca15424845) (leaf 0x4f01e)) (.fork (leaf 0x1ca29451825) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2022043c871) (leaf 0x128649276))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xbc5712e0)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1be33c658c7)) (.fork (leaf 0x101163) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1b62ec4d893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfa1d432835) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1de39c678c7)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7a0d416825)) (.fork (leaf 0x15e2ac4582b) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1181ed)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xcb58f240)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [87, 69, 21] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 7 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da3446688d)) (.fork (leaf 0xce19431843) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13225c4a889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x116a2b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x17e2ec4f89b)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xde1b435863) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x12620c09803)) (.fork (leaf 0x1622a453889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239464869)) (.fork (leaf 0x11e23445883) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc3d802fe)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c234467891)) (.fork (leaf 0x1ca1d436865) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1c22844f891) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c53867)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xb355f2bc)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1be36c6985b)) (.fork (leaf 0x1da1b42682d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1722d41c835)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1a224447889) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd2d9e33a)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 9 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b232462889)) (.fork (leaf 0xba16c2a81d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1a22c448889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b634c4d85b)) (.fork (leaf 0xde1ac3382f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xbe15c27847)) (.fork (leaf 0x15e2ac5382f) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023fc60881)) (.fork (leaf 0x16629451883) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ee3bc73867)) (.fork (leaf 0x102a03) (leaf 0x13a844))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb6565234)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da3344684d)) (.fork (leaf 0xe619431843) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b22844c889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ce394718c3)) (.fork (leaf 0xfa1d439835) (leaf 0x114e22442))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1622bc568ab)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee35c63897)) (.fork (leaf 0xde1ac3184b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x19222424809)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19626c45883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xc6d8623e)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 6 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19a32c6284d)) (.fork (leaf 0xbe16c2b84f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c237c6789f)) (.fork (leaf 0x1e61d439853) (leaf 0x110619268))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023c440871)) (.fork (leaf 0x1822c457891) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ba35469855)) (.fork (leaf 0xd219c32829) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x72064)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1d239c728a9)) (.fork (leaf 0x18622c41803) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xbf57723a)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ca1d432863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x10413f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21dc39857) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1ee3cc6b8d3)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f23646a859)) (.fork (leaf 0xda1ac3282d) (leaf 0x131832))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xda1ac1682b)) (.fork (leaf 0x17a2c45688d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1de39c6786f)) (.fork (leaf 0x19e27c4888f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xce595242)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 4 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19e3346588b)) (.fork (leaf 0xba1542681d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f63cc59873)) (.fork (leaf 0x1a625c49883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021c43786d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xba16c2a853)) (.fork (leaf 0x1622bc568a9) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e635469893)) (.fork (leaf 0x1ce19c31847) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x2022043f841) (leaf 0x13b846))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xba56d236)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a233c6588f)) (.fork (leaf 0x1c61cc35863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17627c4d81b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da39452865)) (.fork (leaf 0xf21d42a835) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ea3946a8c5)) (leaf 0x1ea2f45a895)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23646b859)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762bc5588b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1121ed)) (.fork (leaf 0x19a2b44680d) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xca58d240)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 7 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1da374688cd)) (.fork (leaf 0xd619c32863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13583a))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ea3545a895)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d21a432849) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ce2bc53827) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23a472869)) (.fork (leaf 0x19226444809) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc357f23c)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c2344678c9)) (.fork (leaf 0xd219422825) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023f4768bd)) (.fork (leaf 0x14227c4c821) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239c638a7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xb255d2b8)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f63746d85b)) (.fork (leaf 0xda1942682d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xda14426845) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1da2f45682d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023c4688b1)) (.fork (leaf 0x14224447889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd1d9c336)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 9 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d236464889)) (.fork (leaf 0xfa1742d81d) (leaf 0x124898))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16625449883) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xde1ac2782f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12c828))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023c460881)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee39c53867)) (.fork (leaf 0x1021fc3785f) (leaf 0x125643484))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb8569236)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xd619c31823) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17627c4d88b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e6394718a3)) (.fork (leaf 0xea1cc2a835) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3cc5a8b3)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762b4558a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19a2444688b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xc8589310)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 2 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 6 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ba344668c5)) (.fork (leaf 0x1021842f851) (leaf 0x12689c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23d4798d5)) (.fork (leaf 0x115195) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be36c6789f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1da3345688d)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21a433829) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x109145) (leaf 0x610a212422843084)) (.fork (leaf 0x15e2a4538a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13224444809) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xc157b2f4)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c2344678cd)) (.fork (leaf 0xea1b434865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1de3a473867)) (.fork (leaf 0xfe1dc39837) (leaf 0x11de34270))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1ee3cc738e3)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ba36c6985b)) (.fork (leaf 0xda1ac2682d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1da2c45682d) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x114a27)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x122894)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 4 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b633c658c3)) (.fork (leaf 0xfa1742681d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021c434851) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x20238440861)) (.fork (leaf 0x1622bc56831) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce1dc33847) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x5b036)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x10b131) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x2022043c841) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xbd5732e4)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xd219431845) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17626c4581b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xea1942a835) (leaf 0x1378be))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1a233c668cb)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c23646a859)) (.fork (leaf 0xe21b43584d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x15a29416825)) (.fork (leaf 0x1da2b45582d) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e23bc678af)) (.fork (leaf 0x11518d) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x121812)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 5 (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1a23344684d)) (.fork (leaf 0xe61ac32863) (leaf 0x12781e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b22644b889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x2023846c8a1)) (.fork (leaf 0xf21d439855) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x17a2d4568a5)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235c63857)) (.fork (leaf 0xde1b43582b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x18620c21803)) (.fork (leaf 0x1622a452889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23b4728cd)) (.fork (leaf 0x15623445883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc4d82302)) (leaf 0x17e2bc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e234467851)) (.fork (leaf 0x1ca1b432845) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822844f821) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee39c71867)) (.fork (leaf 0x1021e43a859) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb4561234)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f637c6d85b)) (.fork (leaf 0xe21bc3584f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x20230440841)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f63d4798d3)) (.fork (leaf 0x16224446889) (leaf 0x141852))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x123896)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14243844405953a175438d870288070b8c3a186950d1d0fa651f8a2087c72a8411e81af04590f6e35a87088463068411843d98d8e0e4a1e3c00914d627845298a7e878b218c5ad88668787254c4aa82cc878321cc43682d2877f295c55543bd8baa21cc42743b3889615cc297439f919e0e7a1d4c915121e2ada1d2c40b07e60e8e1b4836b05950e8619588b5073f234c16943938d6a255434743918e262d14386438f8aea14ba1c6c7e1134a257a1c5c88511120b321c4c36506c60b2a1c3c44512a22a9a195caa511620a7c45a4325864a0cac16743859e323ca2185c30b1b090e0e1858d8287030c2c6c0437f861635fa1bec30b1af907160e28c9a86f7071464c4379838a325a1bbc1c519290dd60e28c92860b0c146464373860a322a1b8c30519110dbe1828c8686b30c146424307860e31ba1abc30718d90d561838c6a86a70c1c6344351860e319a1a7c31d182d0d3618e8c1486970c746094349863a30421a3c30d17e90c5618a8be4868b0c545f14317862e2f5a194c31717a90c265e3832906122ee21a1c32917690cfe54c863686772a543144339952a176a19bca570ff2264a19ac2d709b10cce3898b350e210cc61af82ca865f1acc38843278e2e1a7438043198cf219ec55b43118fbe2694408430f9b2e1fec6cc430b9af200046bd407f80fe2a7a183cc6305c63192182cc810d6e320a181cc7115be31ca180cc9d193e04c609886cd1539071664782f51921002e0058c3f189d002e19781c5063a306418d8c0b06322fec18a8beb060a0c0c183830b061e0c040058f271e4a2dea005c00b17110c061808b96861f0c3c5d0430b86162eba183c307177d0c0e1818bce860b0c445ee41c5863a0c6c1868315062e30ac6168c1d182e301c6048bff17ee2f945eb832706120c145db8bb917662e9c0e28ba4864f2f1c1938bc2865f30bc61e432986522e8c16d8ba486530c145d343278cca2a6a18ecc0d05e6303a18dc30d06322fe2186c31b063a0c34184830517922f2c5e18bb717722ecc5d381c317490c7618b8bd886370c545f3431986320c5c1888bda86330c545f4431797a2000c5e9431597be0b845f0431186060c345e64303860e0c0c5de430786160c1c5d6430b861e0c2c5cf430f861e0c447928f2316f10c460058b86861f0c045ca430d86060c245dd4303860e0c0c5d5430786160c1c5ce430b86160c347918f2116ed0c360058b8486170c045c9430986060c145d44303860e0c0c5cd4307860e0c247908f1f16e90c260058b82860f0c045c8430586062e6418283071e3a3c6c5b8430780162dfa182c30117190c0e18183051e3e3c745b9430580162e02181cb8f06032a5c5c5400b95262df2004c009165a002a17fc0091656002a17ec0091652002a17cc009164e002a17bc009163e002a003c00915fe002a002c005158e001a17ac005158a001a179c0051586001a001c0051582001a000c001157e000a171c001157a000a170c0011576000a16dc0011572000a169ca99152a2aca167ca9715262ac2166ca9515322aba165ca93152e2ab2164c00b15120022163ca7700150b1653a800a8587297c00542c193ea002a15fc94100150ade49f800a8567203c00342a7901a001a151c80b000d0a864048006853f201c003429d9002001a14dc7ff000d0a663fe8006852f1f3400142938f96000a147c7c700150a2e3e2800a850b1b1400342838d86001a140c6c1000d09fe35f800684fb1af4003427b8d76001a13cc6b9000d09d6346800284e71a2c00142718d0e000a137c685000509b6341800284d7192400342678c8e001a132c643000d0956320800684a318fc00342438c7a001a11fc63b000d08de30c8002846b185c00142258c2a000a111c613000508863088002843f183c001421b8c1a000a10cc60b0005085e3038006842b181400342118c06001a107c601000d08262ff800683d317f400341d18bf6001a0e7c5f9000d07362fb8006839717d400341c98b8a000a0e3c5bf000507162de8002838716ec0014187800e16e4002416f800e16dc0024163800e16d4002415d800e16cc0024147800e16c4002413f800e16bc002411d800616b4000411b800616ac0004119800616a400041178006169c00041158006169400041138006168c000411180121684005410f8012167c005410d8012167400541038012166c00540f58012166400540e78012165c00540e18012165400540df8b22002206ec58f0011036e2c0800881b315fc00440d78afa002205cc51d001102b628c800881570b3c002409385920012048c2c50009023e1618004811b0afc002408b850a0002044c27f0001021e13e8000810b09e4000408384ea0022040c271001101de136800880e709ac004407182360012037c119000901ae08b800480d30454002405f8226001202dc11100090166087800480af0434002405581c20002029c0dd0001014606c8000809f035c000404d81260012025c08f0009010e04680048083022c002403b8112001201ac087000900ae042800480530204002402780a60012012c0510009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x8bc550466d8cda2a6a358c2e10c3d19c63388a9a8ccf199c54d466f8cde2a6a334c669153519ae3c98aa08baf19ac54d45938f1a2a822a8c78915410d56004859286972a9c4e485510b4500fe01f85d715390c5e1aa834b18b630bc61f8c4518660c5c050cc1b014230721a5cc3f06951ab6550878b16961e3a0a7c14f15391aae208891307e91aa6668871f19a5107620e8aa68d4f110c16545cb85b6205c2f785ca8d4b1c5c197469b872209ec38d82d28d2323744728ab68d1b135c554461b8c362f121a5c34b189116562ca8eec8d171654775430186022fc2306c60d18011a26095813306611a1e55287e3124222c2342c1df15c2078a341caa5082219ee3f188b8865b37ac1968dec8ccb38bc46a8e308cc3214c42889c9007e2a72324c72d032a0b4c00282ce8c8f357c1308d5c8c8b34c46868d148c8737ac43a8dec8c83237c55b463f80fa2a7a31ec3f115b20fea31dc7b50f1118de32a87888be717cc54d46038782180c16944cf89ae2c34267462d91a2233455b4629953e07ec0fb461d8a1e049c26d44bf8ba2212a130c2610f762a6a130caa104c22a7a1a6caa1048215620dfc1c1037e0b2a1a3c4bf15550c7654e84e1032e054218dc12f0ab10c3607d859c860f2a7407d8249029d0c1634b869b153a0924018814e860707a410a884881fb0b6c2e540fb81f603f454e41c591222234166400b860618740e28305062a31fc183834d068e002c186831b063a317c6308c2f0c52306c62880a917d918a65fa8c090c5230746298bff0cc22a6a314cc17180a30546148c39187e312a1a3c347184a30bc61b434d985e0d3461c8c4d0016318230ec13519510c0e65e8cbb0c3a32ac1818cac8c3b0c5463d837306f60d5e09a8ca6862b0d5c30e834b189a0c541a68c3a8c3b31741a58c3f18910d2e18a8c2f186d0c5e1848c20862b0c241a38c2686130d2c30e8629062a0c5c30d83088c530c045f9461d8c1a300a30dca9b178217cc5e146199ad6001c6b646179b4a00146d346159b6620646da46139536397449c8e5e8c2318445538ebf13963af2308cebd09d23afa2cac5951dd2153477345958b2a2aaa307cf0905fe3c2a1a7cf1100123c4a1a6c34718520d3c306831b180d0d1e1a6860f06020d1a307c60d18090c065f6807517dd04d664e8135193a0c0455086d3193d04d654e8c9f026a2aa210ecd21043a348a306cbfd00fe2ffa305cde51bee37e46f58ded1bbe2c4c6eb460785e60b3a173c2b905ce0a1a302c6b30e1d180e3ee88528c03247c48e8ab68bfb000416c85fc8bff179c16945fd85220a1a259cea109663a8a0f8c6b700fe07c2256cea1095a3a8a2fdc70d04f6085c16945f9954a17745b288b68bef2a9c4b08b5712c517d654d825104ce19a22eec8af154909ee384827b0e19016e54f805b0bb701ec16745d99c5e38c44738aa48b9b06540a645c99556287c5b28a2686630d6c19841f983f22a7a19acaa90a0a0cd22a6c54d0b8f154455345358a6a2aaa2e2ca9b0caa170e3da8666811f0ec404783b68b831bf454e413182621b4c55045bf84f209fc3854551947a154455541a58346069416545bd9472251451445bb955213bc09584d08b732a740938a9d01e605dc0aa45b783fa03cc0f145b5821207c22d9c1a500c116c604b809b059516be22a8453059516b627084ed156916ae49c8a9a8b532a943f18913111e28e42d245a7954a22d45ab88b684872a6c33582430ccd08a6114823315fa1e522d2c8b11549168e4ae8aa680b707c40fa805b0b4307fc167459f9d4226a475142b791c623a4169428f851e0adc55b459d83ba2b3c0f044e989d22aa22cdcaa909ae2c4426844878aea121a1c3c3870a65166640d82cc8b2f3bbc2bd8ef08b2b3b9c7748a41154916463888b310e1d163e3da84628b1b26ac4d68ab6898b24c4262458599ae33b22c1cd210406348a2c0c6c707b515fe497890c8afb2ccc338456f95421b243c9456591722a92138c9e90a7d087e10f8271059915863fc89e5083d157e554844b0abb141c299455984522a822abc55503c1154e25a8ab48a9f265c5ad899a8a931b3c2a2c6970d1d13163de84c48a7f2aa42678b2109a514ce2678aa88a3f08fc12a866c8a3b3b4417c8ed28a372bdc11445199d423a8c4d989b505a5145e16987dd117114565118b51145110d621a8aa88a27382470d42f79cd20bdc73544f39de613ca288c7e3154d142649784fb86ba0fc227cc44b0a5d0bf617e8efc89e70bf477d44f19346268455b44038d8e1ad420144c594d629fa261ca53149a2ada21dc7b50f7e10ec54f44bf8a722bd4297422b954208ac5798226895329b452987b914fd129e34f82d2894b069c29a44a1887e2a9a24fc73b0d1d126636487af0e321c4224ac7190e3a2ada248cea109523a8a245c9ed099d121e0d3853a8903212c5af884885fb3bdc17e8ef888eb1d243a382cc88cf0f0c50f44638f1a2d443c9445796360fca21dcaa10372089a21ac9c913a22a9c21f84d088671c245a3870a886321bc4388ab6885f1f74424442b953a1bec5a386f888332aac0d38418884b0acc169441f90c22d7c42f441d8fc628e44ae441b84562a821d0c3a1154910662a58536866f0f0c19b4227844e2a8220bc297059910563da878c88270bf42c240fd81fa1a94553440d90261f5442544078a0e)) (q (ReplayFast.packedGroup 6 0x2a7427b80f9029a2b940a7487f82ee05ec167487d8892152c243487b80fa16ce03385b290ef2a7c080820b03e5219e54e824901d6053a019c033027a00b242ec64b0d61215e4908aa490ab0bbc17882ca908b25344a782cc908325343f9c7f30ebd20fe71d8e231c1a384a14ac29510732a9448985a490672a8436b865d0aa10cd62728aa9086e0cd23d7ce851d290dfe73c8e5506fd1eb67198e428f473844712479f9c2238823c9cdef1c051e466e38dda8c33371c6f046158c3218523c4cd271a79197e6938d428bbf177c688464999f63442323ccfb1a2d0dd61ba8cec826b04d466446399962332230bc13519850df66588cc286df0d143238df0868b0c3c30b8ddc861f0c3c1a2836f06fa363a187c30f1b910d1631783450f5e3552317c6110f5a34fa308c60f0f4634a2307c5df0f3e344a2efc5df0f2633f22efc3750f2233ba1bac35906ea33621acc13506b233121a8c09f0dae197c31d8a9a826b0d4409a8cb28b2b1c940c686488b132a8436b87b50c9e1e2224fc6d512920b8c35a8699093d1526171894f0e8e15222c3c93b0bbd10b649d862e868329cc31c42af885a0aba194c5890681066e2c4819a8557161c155430986123114194861118b10d4618483510c1e311a28ec51d0b291ede3db85948f7f14743df48238f6e1efa408ce9f1d5d203e74e8eae901b3a7c756480b9d3a3ab2404ce7f1d21201e73f8e8e900b39341c148039c5a38fa400ce2b1c7d1ffe7168e3c8ffb38ac71e47f19c1238723f4ce0b1c351f9e6f38dfa8fb737a46fd47cf9bd237f23e6c3791ba50c2e6a4830a8f97352c18547c99a3a34ca3e3cd1f1a691f1667a8d068017002c67247c38016338a184c7c30612308a3e1cc1f18690d3e780834e86f73bfc1a743739e023c121abceff1e090c5618a8ccc86870c54665400b862a002c6674317868632d218ac7c306ae0dec1b98317062a31f23e1c34319711f061a18cb6869f3c0c1a742fd9dea0bf22cacee50b291efe77185948d173b8434547bb9dbe1a2a28ecebb0a391ede75c851c8c373adc30d46139d6a186a306ceb30c190e0e72d8382870339641c042f79cae0bdc3098e6285ef0bdc73746479bb2185e1878dc486f336541bc43779b260dda1b8cd9106e118566c6836e861f0df430a86171b160c3c6cd46178c2e36a230ac6151b6d0c2e6ad830a86a735641a943499aae0d2230ccd5306890df63d7837d0c3235443238d608c3318646b747af9a761eb669287a39a1e1e7e67c879399d61e4666a837599820d6609a8cae86a3315c19441358c2204d41ba835918ea31541a84135826a3282308cc430c1f307c618430197660c021c2cbb106010d3e1c2834f0c1e3c3a1a7c34f1e2d0e161c286110c1e3c32308c34f1e29147628e8ecf0c223b1228ec51d1db1186e30d8ecd0c223b0a30dc51d1dad18363068ecb0c223b02306c51d1da90e0e1c186131ccd0e0e17b8e7287030e043098e6487030bdc738437f86fe184c730437f85ee39b21bcc37906fe0c3c6d1437f8c2e36c21bcc6151b7d0dde1bb8379061e36821bcc6171b5d0dde30a8dbc86e30dc41bb830f1b3d0dde30b8dac86e318546dd436f86de0dc41878d9c86e3185c6d5436f8c2a36e2185c30b06de191c6b4436f8c3235da1a9c38306a6191c6b343538c3235d21a4c3810692191c6b243498c3235ca1a2c37f068a191c6b143458c3235c21a1c34306f20c5c63c8370868704d4652432986520ddc1b7835318ed0ca609a8ca286030d243068301068a0ca41a1861a888b11144a58aa68f1f3b1c4f38ec88f1b24e454d40e385c604e408280e28f1708ec07c81e08c8338bc71885d90c811dfe000881f0fea1f3a311caa1025e0d3230fc2e10c46187a302c7170c090186170806700c118de55087b50c6d16ae2d588ed07ed0b9e00082e68ef70b8c21e80ed01c51dce5508a710c6d1dbe2e9881710a1151617185448b7b0b8403e80608b670b842d944c58b7a2aaa09bc2e3026e041c071400980121312284c9390a1112a600484a8864f0c9c54e436795560d9c1c74231954208f41184311800a0c421c9c2e307250f6617183d887670ecc55544cf8e4a06346298c510cee032c324422d899e2aa20a9caa10ab22ba41164151953a054456d81528ecf1ef400489eb126e29fa29bc5371555147e28f8a9a88072554201446388c62a8204ac2f301291d8e29b8aaa8a5f14bc55545398a722aaa3b0c0070f911c0e3818a9c8ebf00043e7475385f227e23a8c95f154d162e002881085ff0bfc2c5474f8f1e2a823a1c78b15411ce645b8aa48e6f22cc55243c7925a0f1a143c001050d0cfe03f833e8e6722d4552460980061822244c489154d1cc617180e28e0f0b84030402d85b600b2168c00505a112362468aa6891f123c553411f85ea047a0abc15715391c160a88a9c80bb000c02e414d829a2a72380c153153905560aa8a9c89af135c55444d189a22aa226ac4d51551134e2698aa88d1f0b8c34741f383e62a7a0fac1f5153d09de003827683ef07dc54f44d989b22aa237fc961154d1bf64b18aa68df71bfc54e46f98e022a7237bc6fb15391bd64b28aa68dbf0bfc53d46db94462aaa369ca2715551b360048a7e8d8b287c55546c38f222a82360c95b154d1afe5148aaa8d7b289455546bb94422aaa298c53115551ae61168aa0845f) (ReplayFast.packedGroup 6 0x20265858808900f2c2c403438194ea0e021c1ca751c9e0e0a5c1cb0b1cf52e065858e7c8fcb1f945524b7f82121cc2013c14f004e055231dc63b15412df60988a9d025e2aa25bdcaa5059a2d9c3ea85a496f305040a182ca96ef160c69747658ed21d941694b75884e0fc25b9c2d311921fbc4cc4b71953a0904097814e96db279c2994b538fea29fa399c73716a61cca5b3c895112e0b3255eca3915792d8654e870316821702445ca9d007a092444543d39552143c09e8532879717c44f2885e85bf0f2c1e98ab485b30b6416f82ca82a72a8411e8152894b2aac2ba84a496bf1ed43894b5b928a232437e4b59954204ec12e822e96af1f841694b4f9d4226ec7514b4786022c241ac86a90b092cfe2688b2509a52ce612480ba966b24a44864acf80ea1692060c0bd159e0302596c06d03fe078a595c0f9007a13dc0ac4b299542164c361864f08e92c9e1968ddf1b82372a582c2fd0f7613cc5824b1f8f1a16ac1fd809910a92c66409881705992c5e04f823d02a52c561ad8b1b133e1aaa587c2dd1607102c22bc45707e91f0e5538a390fb2168a005cb090f862c3c65f8b0d1606002a587c34300152c3654c8caa96172aa473a84451ced2c2663880fb18e529ce5398aa4960b3c1c1a74b03862e0c52580c6510bd6249257fc6a919592bf654e803109ce26f607c814e808b2a9431388e90bb900be022802f005926ee4de89bb05a52bee21083fc95ef219413d83c08fa31f443f5875e95eb24bc54d4af38c9a19441664aeb806200b20e7c1cf042219a2574c6950ded299633681cd0ccd23be55382d311de1f7c15388529397109c3c683c114ca23c2274c9cb09d12b9654e89c90d4610aa274c4e9154d2b7e3fa82cc95bb1c5c359870a80c701e40314ad38ace2b4629e853a959b19d43398ab694bb2ab452e4acb955204bc563c4e709a12b161748ac3884e18f2560c5e71535213e1e0884f05a52afe03882ce944b381470c8e2714492af64a286da94c7298c4294abb93ce218a34ec5730a750c9e54e87170d3a0c9c59787029573137455a4a379542097451b4ab38e2e0b4a558c5f10e192abe38c870c8fa71f4c3af4aad84aa08fc33443859c4638d2184cc2f06110b061608ab686030e1401f83009547372c6ef4025817e009405d4a9999a205fc6694a979c5e0f5c7184a958d66266c142871095233a1c74b42a9954a1f9454982a8951f0d5c1bd4a8d99a21cb46694a8b8ff60eea544c0f903b52a1e2a5853a856f38bc15b8e30950b094411f8732950703e42474a818aca09942d24a7f8faa1d7a53ec1b5036e0b2a53dc1ab035a0b2a4e8c9d1153a139c55387e31396083a53cc86316b221924e8c5d513a227ea245c48b0e1529de668872519a529d672888571ca529ce6c387e51b1129ae3f1896694cb1e341e285e715352896401883f100a392440383811449298e597885094c31e344318a5f8be22a6a52ec5f50e65296e35089a70d81295631282cc94a3314c62880cb01a20b3a527c68f05991fb6169839f0fda232a520ce271c71018e0318706947b38e472449d395520ba44e94a378276089a519c049024902b60568ab494630f0416987ed10d1213e3ef884e945b1a641664a298dee082437c43bd93920ef2513cb3f0b8128964058e7d140e288e7458a1f9d323aa2503c8230c260bf43dd835709e60dea501c3f7161e0fca363c6c70d960b324feccff1a2922e645c8aa893f721345a9884e93f3189435849d79552141c4eb45618be215824fbc627117527d62e882cc93e7168c14086f493e3173c07e49ef8ce22ce42eb45178fc6083e425820f10a50e8655283a1073e189c28b49ed955204bc4f4caa909ce166a4edc4e70c39276655287e3149616924e9c9d31551275e554813b0a6527562f2870d0422175a4e9c13b0a1e14ca4e3c4ff09ba13622e3caa10472095c35c45638ac6171a41ecaa50c4e23ca41ac835107a1bd24e0caa7119223ba4d8c93d076126be5528a4b0d0d26b63cd856e935714bc2ba8a9e933f026404e82ca9313279c26941f583e62b8c0fa4985859a250c07e497d837a06ec42a49698f361b243ca4965953a1c1456e81568abb049c2ae49638282050c1984961888a250206acaab0aea0d1a069c0d501a62ad24afc6d9025e15424aeca39155615340d3853492b715445a4874e92a306cc0d88854929721ec0d282cb00a2076a0fbca9f03fa04040fb49438dae1b5416649418db2134249fc12b059524f603f86669277277c38e870c8f731ec43dc84f09273090c2eb8215119117ee12e82328537217c431829b0bf524b636886cf059924962e880fc820f041c398487b86be026443d491781d604843984915953e07fc03d81f2921f2a943128a4b11e5240e5538a4b0fc61d42479caa50fc620e2478c2d307821fbc43448ef954e1bd437e87df0d420b4a150c6fd0542168a476c94712920b32475c7d70ebd236627288b8918f251c46346c58aea15ec36248d7847a027c0d0823291ab0b2c0d280e2919326944d382d28eff18c430f41f98fae1dfa0fbca9f03ee2b540fc403385ba027401948c78fb21dfa45cc4d115d61362353c4410d4d22de3d8879908c522d603f863507690496018809d024a00b2459c2bb050d22c63a181b9153d22be55585750a5e229e0de81bb059522863d887970e9d224e08287309117))) (q (q (ReplayFast.packedGroup 6 0x35041a48dcb1bbe37cc7028e131c4638d417b83791d3220443248789061e1e443c9879f06fe3a2474b8eab0c26147417e8a8f09e61a2c3068ea51d4e167c74187ae965f3a8475189b5172d1c0e51c8b888df31c0c59786f8985b03ec4a2841c98571e643d08ab6985317a438d870c92d329c439f8968984f14142514c258c6a199a611c4ef153915164a78544984308040fd8ab494e7353c1278d4c862b29cc18a8aef198d0c5618a8cde95df33446698aef197d307e70083611bfd2e5e7508b971d4530764228a4e98372a9c35187e318331b045b585a2982f2df44a08aa08cef19dc33e82d2846f08dc13a82cc982b068c2278b7e95e32bc40ec4c13953a00fc12481569823098411981a1153d303e1fe840f08022ad2606c81d13e105f6553875116aa1bf2021c64b0c9e0b3201dc17d02f22ad2014c03b008600a404a4c0b995a18e454e8cdb19ba2a64604ccbf06f9301e4c78e92980b2a8404f82410a35300e1308a5f0e19146e550851b08353006550823b14f615625ffc7d5038a1d7a2fdc1a10bf52ff617b8bfb9c6a38dc3328e1f0f3d2fe6550823d0b62156238bca9d0e2e1a7c37c440988122ad25facaa1047a027c2ac46539542194c5fa4bf7813e2c3a5abcaa71472232459c8b9f0d3e2d5a5fac23d0ab12fce555854b16391f1e3e38d0d1a312fc62d7852e97df2a9c51d85a297db244c447890c97d708f40d7823297d327942c04bcb8022005c19882b91703109c1d84ae994e21562522c09f0cae1d0a09bc0f1026d26c61ad8b7492732bac54e82db005a0b3401f8ae88f732a6c3dc893890132a9c2788ab7148a1d42403c575136108a611487428f831f044044383870620221b8c383100d0d261a4837086870d0c66f4a73862a3382404cb8110110de65c08e8c86ef0ddc53983791ba92ede1bb8dd087030ddc6e740a59c960e02051c0a301492ec655282b70e561c9c32046598cb22a6a32bc65715352d6e0a38bca96a72a8411e8a7b0d712ce65ad8aa6960308f404f813b0bf51b2e3658b009657092459545d38ba2174c59c8a9c957b204c5a94a61884e0b541fc49ad957a2aaa4d5c42714c115762ae8aa8914326b455047418e7e2aac3a089aa913f22845504841913e210242ec73d0c4a217245bc8b7154128865558a39128a28820fcc94703f1236655482dd11b10e361c68aa6896317445d844ad9d423a8c25684b0972f12e45cb4a93976e2a82083c44f020d1cce3998aa4836f06dc051835f0b79256e4ad8aa08d2b1cec34a86cf0d1d231e39e86310c422172446c88d118d0cd619a8aa88a9b15345008534867701d419d42a58fca2a4c15246398c2a18e25f3caa714720a825f2ca3f0d792f8e226844f05952f8639f86ba97bf16bc1434bdd94722aaa45dc7e3149622ea5edc0f915392f660978a9c97af2aac4438a5715792f56724838097a717c43844bcb97962a9a5e8c04900592f3e2f7829a814b02941654bcd910e2aaa5e5c8c90d421d42223c44708920b2a5e4c0a30e0d2f1e3e0880697070d641ba8585153232fa014c0290056077a4dbce3505ef2e0c72282f683eb26dc751404b83ea2a7a021c043009a077a01dc03b0096077a559c71b15652f16010801f14a12c4e7138a3d947a0e023d6cdeb162637b21bfc7ad06fd166640e8598963b2aac2988b1d0ec52f0e49785f110c52f0654d892f0ccd01060ed804103c12efe68a8d2a94472e0451145a183fa16825dec6b313ca2eee3858b4b0e1d2ee6553869f0b45227644c889d05992ae62718ab8976f08bc56b8226976b23244cd48b3889a22ca5d9c2cb0b6200b2258c4b115692ec636585ca8b6b2a7c2bc85b4882b105455045539d423a8c25985528ecb34843b28d22975f2a74120870483270f54209418f831e064c55a4b97896e0b3c4d98b96975b38e47548e491d320e045d5cb811d152ea654e812b17312e9e3ce89c50dbd2e9632e865b05992e8e03a8838820f04e40834ba181f61b025a2c71f07212c1e1db8b07076903be07680ef0ea12a2e3fb8a8a96832d045534997933a2d144cb4b9f954e28e44a28b40950b2a94542861e97332a742778b9896831d445a086f4973b23a44648b9b80060f441674b99807a053a5cbc00305a52e563fb875e972703ac5c8c24903b52e3e40d88ea971b093c0ed4b8b90361d7a5c4c94514ae28aa5c3cdf30c852abe429820f05460b4a3d9c7b3155d2c2e55581b9071d2c266688cd3031a0654167405f829e017c382406983b601a40ef4adf8be2175a055c0ab059d25a63da8968825b04b40a74a75987e0c22492c54b0d391b4632786d10bda2492512c9e507b62b7c20f44158caa1052503c2f505a51e3e3c78a75161637e47038df3144920163c78a068f6f1e3c3db47c194ea20121bfcb0b14ea0dfa306c78f0c190bde53a82f68c2b2c243e0430f94e61852180cb0914e60c041878de086e329cc1b8461196120c043088d4286ef29cc1bb47cd94e61f321a1cb0906850c5e5848316826b0c045848134862b2c2418a4345961229cc18083448bbf2c2418085de8c1f2c24180860e86df0c045848a7306de380a30bc3011612185a317cb09060218ba5c2c3011612184469e437596120c041ba435996120c041ac430996120c0418447c580161f12411c78f104514763c7851c8f7f1e3c3df461b8f1e186a309c78f0c25) (ReplayFast.packedGroup 6 0x35062c286488d1738bc7188a97140d13ce34584f29a7f37346ef4a0791d2281a69ece2319b337cc6648e12947b28e466c48119c4e28f44084bad8bca1c2a402ccd119a62c241798cce8bb72eb440243bb87760edc15a85da9a7735041a440ab8b0a340468a4035877600d40554b0597aa202c5d58e991d52184c582478b83421554100878a85730ae41434c318ace150429a424b849630c2317c62f061d287e4058bab143e201269ac4b709720b3a699c7fb076134c63f18a39150134a675089a91d450d8e1b188b29a4f17a43864d258566159207ec043059a17b407e48938376224a5a3cb470595347e1ae840b013e0ff2606c5e3181934761668b4d8c6a21722c9c7b50c762d342c94d178efe0b32689c32d1b813446021824286df0dbc5534d0f881e0bfa684c40f15691d8e2b485410ec51e4e3c887929a0f1f545ca4299853a0a642b24cfd8b1a23842c547d18fa229541954c55884231525f0caab147e2f8215fc28b057d0836690820d1a4533ee0fb805a97d317c45f44cf98d6e10ca3f5c0f10e611f4e3f587d299eb1a9416985e50d350e3e1ae838e99e71f8c2ee4cf18dc217da677caa705a6232413f85f6926b32fc30b893499db095c11947f38fb21fca675c35d01a933a60b3815099cf24dc49384f099cb25c44324ce3952e0b3c670ce2f07a238c266fc1b119851c0e4438702926b161457f80a08d9b24d43664b9b9c5e38c454b8b9b056d33663f185a499172a9c3f08c8a99af1f643fa875e8e4b1c945de4cd58fb21692667c7250e5a0b4a666c0eb1829332e495890c998703ac3984c9d86ba0d1a60fc1cd04221c325c1c33107e12dd61b0888f16e92cce66182d281db03b45b84ac19c5e0f34718487987822b02434c2b3053a266220dc865166621a2160c87905a5096612c841a857f0afc1604b4787120b9a3ddc7bb09e514f629e854315691fa61ae8ac48b2f307c2cb87e89023165c60f8810814332740508b828f1f307c2cb878e94e732740508b46900b165c4024793983e1e4a180cc9d014229cc18046118142327430847f1983e1fc2289cc1f0a2504d605081348bbf028464e85de8c1f028464e860e8c2f028430b462f814232743174b85814232745c24375814232741ba435981420d62184c0a10611161664e85848f8b32743e2400b993a002c67a8d0885fb165c17e44f38b2e13ca664cc1f1c09331664e8cf29793327467843ff983e381a03cc3ff156a10841fd406580f201945e44cc38fde23c459988648afb15f43364cc19266179c5184cbd926617b442f4af98ff2267229ccaab0a722be42984cbb8d66269c5ae448d81da1cc21b7c0f90a96122206bc0ff0e6102b624680ad0912035c2464345993a307c05083450f261eb41b74b058b2e1efc5824cb98b06342a65bcc69114132d60038ab4996703ec0be4cb194722a92657c69917dd32a62f882430535084e1098ab48bc317844f8465f8cbe0d2227bc4f7029d11ee2b1847b0fc61bd2653ca9b125e2b7a652c2431879328e3f18c6297cb2aac4478be48f5b1eb46eb45978b2e2a7a650cd1b0c89327e4a187b50f2908361068a9e912703b44494c9d99ce06a46744c9b955213bc45c4b77953e343468c8b76835306a454f4c99813e102c1f94c9795560d742ba8b22992b1e3431e4b2395562c8c2974c938f6a2ca2153c2a7153532462ba8c6a991f12c423a4c8d8d4e1342153c5f1054d20865d58e98903f207c41082cc99172a9c4d286f4927f04cc49f4c898f120c3a643caa7134a2d0256ac7ef10c90ee61dc8ad507753216690820b1a45320e67b858319fe2efa640c0f9132d31fe21f854b1505265e1248b2c854f1e3421389e50fde265c153886098fb03ec3a84c7b98a63144340867f156d31e627484d298ef2aa421f88d898eb03c40714a75814229d2639cd011a2a30ca435c92f10d531c61c08de2971722645c54a83954e139c5414c6f859631b603e83b098d710fc1ae8a8696472c8c29a4c698e761cf41664bf3887e2fca633caa507ea0fc449083610ac93196554843f13d9318e55289130ac91b2e40e86ca98c313bc2694c5f81a6175a62ec13b0bf5316e03a873696bb26645ae899a98b303ec07c85a298af04e409e83a28847108c62ac40107e91026099812b07450c6e550823b154206bc18d43ff87fe1022096ca9d006204b2503c3d111c6281a627c03f007a2142626c3491a563502060c0c10186246c567422f834208ba625c035059d3126392870a8ef704243bd434994e60d22187ca73061d0d4e53983528f9729cc3e5430b94e60c2a1a2ca7306890dbe539836e988f2a9451f85a4988b09f43854a07940e0b3a55dc50515750ac6158828698870edc1da878d0ff621a202cc05900ae055261ec92f053530ee08584a2806b0eec01a83b095830f1456088f098732aac51f88870db530de1748a238a1e14fa3f4cdcb1bca182c3e78e070fd2385c3fe8e27178e38e44058bd5144620121f4caab111e0fa261ac6651c3d22ae2ba8a9e9153099445588a9155d11162228aa896d72aa4277812f09a12b5e5508b5915ae28da547c8ad16d62a3a5e7c821179d09ee2f887b504f522066f588811bd930ce2c18d2a98472aa43648c23128130c62a382fe915b22b445586c08bdf20842f7885e951f22b445585a2932b264c5b58994902329cc74986471a56)) (q (ReplayFast.packedGroup 6 0x9240d385b7128a28e42ba87e31726076c0ee80fb01f231640ff817d09d226a45ce88c90006168415a82d106260eec29583890266166a0f7ca9d160e023c1eb82cf031e07b601b8150818b36ac54e8aa91b62244c54d892b0caa031451c8a71171224343a487470b31031654e8aa91b622a7c1b18a9b0f6a19544958b110fc6279c062844508a611542648cbb03da111465d8a9b0f6a195449589130fc601d403387390b5e234c1cf82db14ca18d445e8b8b164907b60f7856319460e7c2f28a650bae18d445e8c1f1716250a062ca9d155236c454f836315361ed432a892b1622069c48987e313ce031403a8ba30e72158c298853708120fb42cd84e909de0c0c0d381ec86070e8c018802d0be617142eb83030cb9031654f8a9d15520d8c6d88a9b0f6a19544958b110a1613fc4f380c50ac622fc65140c5834e1d8c124853916ba10241ef83ed0062166c01680c509da36ca6d5c81512521fe41e58a9a83df267c54d81a7049216dc0ee81ff03de00c4017802d059e17cc00282430bae0b4c33e80c283df267c0d382cb074601840f7853483db03ac66f81ed0b392d760d38b93074614e2592c7b5059a250c35a83db16ba179446448bf917e23143598a65073d0d8e5548815164a2a7c48987e3153a069c4608dab1b42328c5408c9d10f629c442a8363059604cc2688da51536253c4a68c9094f327142184a318b3627a427484ef14b62aba4fbc8d313ed17a61e08a310bd229e26dac28305a536ce2f98c5e9b632a84097843c9b5f2a7412483070e0a05f41c68ccf175a2322527c943149d27c617089f112860b3407d868e9b5b04ac6614dab9542027c18d4da991da2e3c1664da7973a000c1dd4da589d213bc27386f50b460a045574d07800e2ada454c4e909de11ec4d388a8999b251c68348c18256333232ec39f117a230432e4da3859a23b434c85a29b43158c51c8b1c8cbb1acc4ca465b8cba196c5d288ed0fb22e52298c563147214c257cc2cd05b616ba1bdca5715f10d5e1ab837a9b3f175c1218d9d983e0b4a6cdc2850d813666629867718a11c8e3908723156d297654d8c1f14b9365e184837c9b2b378c6c9cdf719890f3601e840b0175034e62980d318a1063e1eb83cd031d35be3d18bfc9ab7127c6ad4d6d818602f403a89ae9abb33dc67f86471add075654e824903aa2e626adc88d1749318e2a08412966f38a471c419199a20644669421d9226318c59b873884273484691821d0425351e6ad8cd09a633a844d48ea299bb33446678cd297ff109c27d47f18bca1c323e5c81b023a2ffa21ecaa1035e2fd209bc43d035604da1bbc7cb06ed0c2e18583768f9b1f2c3e6437386161f3217ec2fd06e50d5e17e835687ff0ffc3f84cd787fe3862662c3ff1c2d0d0e1a18cc4862b0c5466243539a8e0d4a5e4ccdd179115ee2bd8a9e992320546b64bf197e22aaa458c1a9116131fe0d18d5c85ff0bfc5524a3d947a2a92618cc311555164e2c98aa0986f251c66b48859a622a923f9c8850fe51d8e3b18aaa88f713a423d4c03834e3242547ca8f154d144627784e909ce144424049698caa25a25adcc3715512c060b18b5a8ca7193c32947a984ba300a3c4c1a11601116612787a88893111422c412188920482368cc7f154d184640b86d0846f184454f41c9839208da187c789061d364612183c09b1f17942eb49f18366019c0ed45e38bc627c26bfcc5318a235fc5284d8d8ac6152c3438aa69b17152c2984d89849e09043a14b85970a0c3a56dcadb1d412c165e38e39160931ce695865e8c23343463943498c220d22117caa1047608ba544c54b1511287e7498aa71d02167c50f4d878b0a191a3c4c5df0b061e2265ac5eb0e1122fe45f88c313292b265608cb50c811c060aa8ac90e01302e6058bc8999320ec20d4c439bea33222ffc85d118e01fc1e0841b18861fec1d887330f1a238c2ff88629acf0b2c53e8b7e9aa70f045e14a5d8bca19c247ac5851ace334a2a1cc5318a2354c52844f594ba23d412142ff8fba238c631418f831e0b3a129c4f50a86103c12982fe9b0b314c628867f0d02130a6c1ca3f1555073610881cd0e15359e6568d67153917f62fe830e9b033a847518519097212dc3034d7f800a19da4b2c96502ae267607d85a2912726943f7899c824304844494b23955606e45914d7d830e05740b78b72986730cc54f4d1f86f23a62440c42705aa347a2fecd410f11111e22385fc858337ac6f68881058135ee3fa83ca9af32a842d8834c970f33245c34d779542027c1a64d759bbe35626b9ca7b046535c632b809f0aa135be54f85831a5535b64978af317d935ae7178e311ad30f341ea8ab489ef2a7401e84f6993b2aac2b88c9c82e705cc65f4d678b0a02842678cd08c532a7c12d86289a8b35141a94d6585c203f26b1cea113523a8a503c3d7140d336e66d8bc89ac3104c3bdc39703e504a6094877a98df0cc46374d5f8a8214ea6aec0eb16fd356e2ca8cd298db0d946364d599be633226abc03d175d3556167806d03b12c0e16a8b029aa70bd433b4d519346268454d87b50be2175c1218d4f863223226a6c37d0b0901360d881b3059500ae015804d160d352e1ae8ac29a6b38bc7188ce307aa0f340c74adb9a6a3a8a2edcdf70ffa0ffc5e38e171016389c2ed41dd83ba2b6c0ef4d498b0a34026a1c7b517a5) (ReplayFast.packedGroup 6 0x2f0c2f88d9087af158c51f8538818b20642684059955201641eb8aa900b22a7c062850d13ce0fb2203ccc510210f5e54e84bb098e11542298127133e0f5c2d7887b153d0fb654e81a703de049c0fc87e30aea0d746018da110f60d1c29d8855128a15042a388b90c7a0ad423d84e90f1a10844d18c59153616b401d84a9000e304c3008510863721544cf85bc80b32aa40628059153e12ec26484c713ce352c2298455153617c454e831b0f6a0d742ba895d087e11144cf887b0a1216bc20f83d100620c1c6d7897702f90f963fd807f07690c6e22a8453063507ae76e85390a96287a0ebc9330ac104263fc8933079503766868348815f17c412140738f6a1b544a18043184901665548073153e03141ae857512ba279c54e82d1158a02bc4f384cb097a25f402c80dd0be22a6a06ec97d153a0b4406e82ef06ba0bc44578945158a127c40c8c3706ba15d44ae87e3153604241708625169a17fc42a887d16010376124887b10aa337c07586b7165a05542ca8bba815f18f43c680dd153617c43da841f0ff60a1c1e8835d0c7a2a6c210878d05a215d44ae87e3015e0d74562863d0f1a2a6c2f8841f0fea0b442ba895d093e010c0eb8b190c4a26bc4ec8457123e02744cf88af025606ec4a284a909a214ec6a8847a83af1f8c0eb80d4815f09240d38c03090e0d1c43d8547128a075c25483e500ea02bc0f543e58fc61a1c2d28457123e20a432b8d510de907ae49f84d0815f13842748c2118b2078a02cc2f306ba2a74168857512ba1f8c5408857153617c43da83d107da1e344998b1f0b56337c0758867015e092402c802703c60b3c0f5808e83af25143c689cb13562a6c4d386b30be21ed4254899b0e1616fc526872114f2259a084c04312860b3413d85e101df0f0459940739552140c27e8a9f018a0d742ba895d0fc62a741688739153a2aa454f82d106ba01cc54d87b507d901ce54e8aa9153e031416885050a0613f41ae857512ba1f8c4f3807301de17c454d40ef86ba25f434e82ef05e222bc2658a9d05a214144f38109153a1e34177835d05e222bc4be84cb10320b442ba895d0fc6279c54d87b51266126c61b8945093e31bc1d8804316fe01fc077867112f61022084ca9b1032218c1e0841f0ff625f41ae87e30f6a09ec36a853702120f940eb85bd18fe2152084c807186e010a039c8b30c7a1e3454d85f1083e1d8c409807310262a6c3da85f10fc604cc04e84d108ae13a427386870c4a2c644a186990b8a101a039c0730256267c1658457037a19742de407389a2139c27684e906ba22bc3fd82d10c7a2a6c3da85f10f1a1d0432d87b50aea1b544a1804305c2189442e893d05961ccc45a81bb021201cc2da465b84f61c3432d899f1ae206ec5bf8a131339196e22b89210532196c288476395361ed42f8878d13560a6c1e089410d4213a4273857e8e7309240d38c9d090e230443d85470a822154459863d133e0b2c3c684211536115c16d8133006230842f887b51242134456784e903c6030c62c8c5f0c96211218dcaa101460c6a32ec0750d0d196e10482d280e735a403981f28b8b09cc2d1457f8d820a14622453790822d344a14409839a23221f6ca4b0fc6189c54089af0e662a6c12882670be219c433486570b550f462fa8aad0e650b9e5408aaf0ac9063e1e8818e818b2aa406282e7153e114c22a899f0976131c54e812707ae21ec2d743d7953a00c46748aea877719542bf4313878223c42f383c485cf2aa40628815153a049c48987e3153e069c0f7857506ba21ec6d08347090e215451e8565128a22a426840a59c6a029215ac9bf13421bd2117c2dd193507e6550825d045d07be07580e2818b244c5548a9d153e0314168831315522c4428584ff018a2a7454f82d1093e292c48987e313ce087448789d9107a16640f7891305a2127c48785991496279c666865b12860b3460683a10d660bfc54d41ef8aea0d7421381ef088a114c22a843f099212ec580899f07fa103c54d86550f6a0ad416d803115d61f441668da90be62a2c0fc82471ad107be1ae807503de0b9c099812b133e0b2c0de85bc862720546ad8a9b125e2434538831286c72a6c3da892f19490bfe3da8cb485a32a840978c04856b115422285750b5e0e2403e8c6d160e1fec17f8b8f1b520b4c4a18c0c83f3053c38280fb199e240c4bb870a83df292c48987e3146207bc34c859883df166c4f484e9151d03165548a9f153a07e454e8249153e069c3f180c50aea0d744ae8ba30b6e21ec554842703de251412481a70fc615d44ae8ba30b6e244c4428ca3056a14941b182490fc60b421b1c59b026604ac5a341ef884e2c44285857506ba257443d81a71862129406a8ca30a8e114c22a84c9097616bc0f7899f00f600bc16783d1077507e618989451b6229c40fc88150fc615d41ae895d174621ec4898885194636941f6852506c604cc09584cb05960a1c3fd83d715350fb64a28c0306ba36c40d3824913ce121c5c981db08a6131c264894b133e03ec16d8aeb02fa11d42f989a714560f0467243df8f1a2fb21ebc92f07950d8e6d88a7110f6134442a82e319222a6a189c8150fc615d41ae895d10f62a746d8891313ce0354540845308aa131c26484bb0b5e267c0188aeb02a217cc39283c117862a6a181cbb71bc50b46274847b18b223245968da6856b)))) (q (q (q (ReplayFast.packedGroup 6 0x182c6e68c890c9230bc5394185954e28e44e487e3084e2c0c22b8c670d561a1c1328b570baa1202045c09119561b74379858e8093022c1af8b11084e0ba44cf833119360124016803f03090e1e1278b8c867b0aac174850f07a614cc09c83308653314c33f8c5086471c6c37d42ab83b22aac53882e9158507661ae82ab087e2a9c4e482ab08aa114c21f8aa7088a076448288f7121229c41748427184a1f8c0fb82e70ac6129454f42ab83b20ba4287853318ae0f4c538804705ca22bc54f42a981f62352148ca4b00b507661ae8ac483072a9c46486fd1916129a023c2e9008d02de553808d93921a8c20e4047808e2a6a044caab0e7e29c41f4405b954e272460d4047808e0aac234846508860a442138a9f0b063434044844500b63b6c555850f0f1221ec64d899f1a6e1a9c5888dc100920494017802d011a32ac2d08317062a002c3e4837303b205b467b859d1a0606a468c85c91a5e295c6a28e1f070202dc53a8091190634ec0c186550f6a256a0c1c50f084e02346e084430112267c2358e8308be3a8421b8e9308d239041fc8e0d05520ab47588329100638bc560868b19c60e544398101023e0c8c0c1833c83b3223c44b889506c224b41fc8a79016f02dc0ec42ab80b60a441558aab154e28e435e8b048557016c5328aaa85232a7c023808905222d6c43d8b108523016c5558b51154e2f5c70f87e5173e26844d489a3134e167c51c8a7114ce2a7c0238089088a143c3c4887b14ca2b0c58889ad09a627242bd89751b0a168c17d8d0d153e160c55386a319ee1f143e480fb1d26383469b8e8115563ac45388e4114da299c0448edb1b820a941b982ab08b6112402981a3187e0c2430a83151a0634646978d450702087c2cb8d3b1906307c6178134843f2a7c7178b9b056e19041cb81fd10ee047c18c87990f621cd43b0416d95561cfc51f86bc82b7175c1218b8e8053168401482ce808f2a6c02d8aab008e2c1402d8a651555011e2878b25008d021603f8bca808f2a7c3c48a9f18fe021c43d804705223232023ca9f00b6318465a8743049e31fc287821f09b22aac35e8a3f10f6158c213847108fa056c4898aab010a011c0b6421f953e21ec5a3416d94ae17220adc47d08e2244c43d84270d8a011e2878387043e2c7c023815b02da0a342d0811f1aa9021e0d18c74810b087c58f8b5b008e056c0b68085010e0a342d0811f189519be3378b3b0cd12d1e5a38ac2812b01b404a41d98166076265ac05b14ca2aaa652c2cb034a31d264dc87b191b00cc1654c7f80b6318455587e5154e2e7c51c8a21128a1b4c4b9854516ce274c2c44c6d954e272434b894f0839318602d8aab0a1e29c41e9853302720cc456140cf8b42033c61046df923e1b7a495c655125616645f64b058c2228c423a48039b96182c6f28cc50f9e389c1ff880316092e365788b8c8dbf299c51a86de897f207425f4c45910627da015c02b059d30964cf840b07f92abe2cc8aae87170e2c68e4b11827a2c4210fc7e50a1e136458f84e9010a087a60fc091161a336a43aceb10c25016e02d8a9a843f0c8c40a887510a507d60fa8ea0836706cc03041f7954e1a7c4d386fe80b7016c1748d4a830b1aac240402980da00a202dcc1f08aa02244cf82e90a1e109c0c28261153e069c2ba887b03ee16bc09e8049005e023402d4185984a307c21f835d0fca06142228bd10caa087c54f4c379226195440a890c843f0d7421f8aa71392244c22287890aea21ec4ae85af17720b9c16d89091036087c4ad4c25983e1154044899f05d2102c01983a3084e0ff210fc5a3043e169260fc18506ba035454f4be58ada2ad25e8caa713922d8c1a5c69706962efe2528a9e96c72d8c44881c50b3212fa5ddcbb905cd2e3e4d089a31a9d2e2e0938c609713292c6d14b5d99fe2efc69d4b47810e2c7a30ec4ef0c39024631c86a919b502360468091064527364e684d8959307f45644b25826214ca58fc50f07a614cc588c13905950ea61d48a80959303dc2ce4033809200ca0c2c185153d2a3e21383fc830b06141748a650fca069c6018aa7147227245d18a8f088a022429584550a4a10744cf80fb0d46076c213887b07fa16bc05b813d17a12a3e6018aa7139228e40c2891305d229943f2850f09b20bec5cf89a7102a0b9a0c2c2e91a9506060c08185059d29e639f879b0e8529964478361158528c64a98abc8d7b1af45b786ba937b21cc4b8841a8e871d0c59d86c2933734ac1a9494b84da168a47ac3811b2902f601e840b017923c601f8984917f100421083f6917b08bc587845308aa267a45acaab14e22f92454cdf707fd21f6706879e8f3b2a742738a9d04761e72431cd57153921063f1884a905310fc4f44811953a09245cc42e585ca0ae2077ca77151a03ba3e8cdd70c861e4a203cdd70c861f9c6f18df707fe1ff45e384068f3b03e40aa47639c620f545644739953a139c07c8b708e57102c530462d873e1cac3164721849226f234ecb0f05ba026404e8c8c8cbb2a745508241025e2bf4600465b85de110426845ff94f62fe22e2ca5f178116d616e8c228ac3299c3ce86c28ab7156c687434f953630fc47a42fd85fa0d3a29bc0030e5a0662281c7d51071132e2ba83890a75132653883ba898f2a7402c8aa7087e139c1b744bd88022bea204ca9b0f6a205454d8655125e) (ReplayFast.packedGroup 6 0x15d42d7807d153624bc0eb8d33079507be55482f105de0fac0f78aab115e21ec2d741ef83de0afa161c48f157e055215fcaa114e225544a98aa519222a6a0f7c1ef114628c455241ef98fe2a8453881ef114a0afc5848a9a857f250c55484750b9612c41f041ef95520ba44f28c7f154229c417882ef07ce0fac40c85ef08d611d435686c50ba60b8442a8c8316922d2c54e83c71582069428f81ef1b5a1adc4cc899305862f0c15f887310da246416382c5121a1af442c8c030e162a945428cee857f0afc6534c83954229c423584750c6e2a6a5e1cbc315352b063fd87f91581174e2358aa9059a0b8c43d885488d72aa463f8aa10dae172c25883e1953a00fc17783e107de21ec2e98855127e01d42d4886708d62a9a2f7cc7f154229c455483e707d6133426085ef0ff61fe456086c50e9211d44a185cb096200fc43d886710a917be55482e913ca320c2f7892f1535320e5508a7115520bc464182e10d4e16bc5538cb10091320e55482cd05c621ec42a4c7f9542195454d4ac1876201fc54d87b5158131d606a85a898c32aa42998ae709b12706553894514762702625caa90882236261bcb110abd291e5218a47156d24d649a8b84809301245554c2d8d7a2aaa612c81917a10a2614482b0949f324c55046af8d5e1a4c5274c1f8d4e276a0bbc8730c11047e0fe8177023d2ce634f8b388b872a6c2f5864f0b85306e0938a9c957f009c55f4629953e069c31441e1834e30840f04bdf93922a74554893f17a1218e54e84ef10c52c8e4228aaa8db71cfc51d86da8d7728e435d486197be0b2a151caab06ba2c8a14ec29d05462182212cbb9084a1bd260bc69707b1305609384d297a313a42684bc1825e1b645504b95982e13425c6c8151aa52e1665f8a9d19561aa46a647d78fae2e525b1c6cb08060b321dac7fb0ff20ed21ccc3991c5d2d863a3839287ab38dc17b41ed83da0b3a0c7c3d5031d2c960be86f509d22c9226ac6d909a92d1e28b82d2964b03ec3518154963f13a426a4b099542250c31b4b0593522e7a581c81517d903b654e84e701d928b655384450b5e168c16d8a2c95fb2a7427380f910fe049c3794ac18be22f0252ac0fb049e00fc378814e846f29d430a8cc719b608da4ebc44f089a267a487c4e9083922f63f189c918da12042e88b668e872aa409384e70cb51aee5558a71111e1aea315ca9d0d920c9a2a7c6d90a65147e43d88c110a90fb643d8c1510a90f964ba8e9282f72a740bd803712c908fe11f82510e650d0649082e6867f2aa4283844b0d1909e654e835d0c7a1e3455481270abe2af445e8aa70fc6147c13c835d0c7a10a454e8aa9024e2a9c04e80990b5e2db41f68a9e84f3115c490868715020cfc27484d31172262429483410ea2153c07d827904da1bcc4e58b1902ce0b8409285ae86832a6c4d388c9171e0f042f3866f07ca218219fca9b154e1f8c2d186f5090223245c785e70b9e19bc3a18219067618ac1a0833e8a3f2a74465835d0c7a2a6c214878d154e1f8c55482b511d61a0c22b8657013a02642d788b909d21bd44d185650e6618043d8851f11922e3c2f385d691d7237c6b488e71a0d1d8e3b18e2e91972aa40938501100713842694799866218f23a1c69914a91cd658c87f28503168c37a82810c051c8643d860a8e0334345c246fb926618cc46546f38e022a7236ec445087e1b6a33fc06707f104de5548437026e21544eb460f8c96256a305c6a7194916766e087d08b2f2a94448890e8b1f1fd4475458596121aa454e434d83521cfc1a6455b954206b40a944bf876e1e3442f44a78e422a7223eca9d04922bf2235c4e715510d2653a8615198e336c1be85851aba33dc30783491972197a234c657013e118a232c5d516c100ce174803285230a44553445f93922102196caab14720cb2061c0670185011e2aa84128067011c54f803310f611045888b210a1e134a22dc6110599011e54f804705ca21ec58f424d89c609342ad43f981f22e42196c8450d750ae64418cca81b711cc06d859c83b32a9c3f08c86806700cc54d404988ea1aea019c2b9154e01240198445155628e40ec82b914ca2aaa0ecc6bb160900ce0ec82b91556011c0198a9f10f60cb2172c35b05c90cb6553894513920cb420e835b05510cb655389c906590fa612483cc87a7144c3fe43958b5e035215cc1d90572114c22a836c85730764023842706ba102c1fe82b901322c7a1b6c42706ba309219ecaa70d2e25242d1432d954e0ae461688d483b32a6c024832d03b20cf447e8c36867b012432a8913125e24320eccaa71392244c3f184bf111e224447681d8865b2a9c0248d4b15862aac1b08a39065a111435d8b0515350cb6561835b06be2c7a155c7a10dbd087e4cf83f283ef2a9c34f89a70bed0766555836d154e1f8c5e8418596c60b9a045c88314862344651405b95661c52024ca9b05560cf40ec8aab14e22d445368a6700922d6c221813d0661014e53a80908093111455583611d62390476d82e90a1e2a9c7408a3917ae167c4d689c90fc6016c70f8a4d153e343420e8c8b03ee0ad45a08cf70af603ec6cc89a912ea160c3c487c51c1a3a4c3e48d370092014c02a821f187e0c2430a83151a0634646978d4506ee061432b808b190634ec5db85971b820cb45c587db1956144c3fe8bc7143e2f5471c8e27198a)) (q (ReplayFast.packedGroup 6 0x1d963b28a9f0006321416747cb8bca1c6c1c84707835e2c5a0dfc1bf0a751bde37a8b4109d2305454e46c589d2166a35ec89d08dd1ac63c68a9b0c9e192c2f88a24865b2aac44a832c84e709cc4a5469d85ba3262349c8190abd19be11d8d728cb714042868ab48ca321cc1e2448d85961a9c24640bb8e6e01d405d44678066119c54e4645963229fa318cb3905a51886222894513da2a9a30ec1a1159116f654e892d0ded14de55485070896135a296c57918dd14ae0198a9c8a4b2aa42278532895317c44f283da860b2784182445f925e2c0a21dc655117d101e555844b19390f7e16e846a8683047408c80fb01f230745534305926e12a2156c42906a90a962b38be484f32aac5b38be08437188431886b083c329d449a419b834208f459640a194e6028454e41719b162aaa0b4c16f02c6366454d406f8b062a7a02cc4550a5a114c295899f00b205c442a405980de016440a816882e305c4030416980de1154229899f087e2a9c51c852d0a56087c343807502d216f454f416980de1154229899f087e2a9c3f18a390a56087c42b8a8107e21e342058445059605a4562819b153a24fc0188aeb0be6067437a875109d20c1a0b4c52b158a05a20cec97112d6107a0cdcaa70fc6066a0b4c06f08aa114c21f8aa70fc628e4295821f10ae2a04205819b088a10fc5538a390fc601bc22a8453133e14ac10f82c505960fc43c68687081e2a6c0b4852d153a188c49f847515d628ac2f98a6d14ce06740eb8a9a833b10ec0ce821b0f0209e4512419d954e354433386f50ea2086427483050599066e4e4819d090105a60b482db0b5e1154229899f0a5a14ac2de8a9e82d30b6c03385ae80df1154229899f0a5a14ac03782db0b5e019c156406f943a1154229899f087e14b45b38c6d153a188c0b4893f068210fc5b38c6d195a0c5c18a800b08aa114c4cf816910aa30fc1848c0b1a0a1f1c443888f09f610a47068457081e2a74165893f15d600c42958ac508962a9c44a88970a5a188c7588b0f1b8222fc7208e1f141a28743f18a391d02149422280b1016a30bc62880a11a02346c32287cd033613842748561145a259407d826f061a33dc6ae806f07be0784109835302c2342c1c082331a6e1a4c15243df95361ed41b0889507e21e3415389e50be209ec1ed80431b3d0d061a08895112e10fc55387e314721494296844509d2158451680fb17210d06124819a855f099c12883c6855b16f454f42a59736101a0cdc43f154e11142928115023a025c35a849f060a27c42d741698a5614b422a8453133e019c2de8a9e80b3016422a8453133e10fc55385250a5a14ac2228169153a188c1578857147a01d4383817180fa2a7a0b4caa70fc628e414889c91772168c1a0806701f6076c11e82af1541016622a8453133e14b4295805908aa114c16582db133e10fc55387e314721494296852b088a225c4478b6714ca225422b88bf09f631b442b840f0f1a10a454e893f15d6188c2f983c502d220ec2d18a2d060a0c342708c21153d05a66368a9d154e1444182809680b30f7c22a84530596102c42b899f087e2a9c3f1845f10ae10fc55387e314722a04341840b08aa114c4cf852d088a06740b4803f10ae1f8c5408b791766016421a8bba80b32a7442b87e3048208cc0b88da5007e1f8c0a78baf00be03ec03b85a302fa0e34421884709a6269c02c80b915020a9416982ad033614da0b4c45508a60b2c16d899f153a24fc5758857087e2a9c3f18a39150211143418a9d1b4a2a8401f8a3d00ea102c22985250a5a05a424f8625157a0b3222fc45f1096214454e84e9127e00c4575852d08a610fc5538857147a01d43f18a391502102c222852502d22c041e043df855e2a845bc823d0ab10abe1f983df0caa2a6a0cecaa7139217545ab4169953a2a9c0ee830702a20204037817d02d2134c4648059017214dc15282af03390f7e1f983fd14e20f7a2f7c2cd0bd6261218fc78d063e107a1a1c34319a20c5418b8cad19562bb46694339807e0ce2140c20f05010d062058340830b0614552436d964a2a9a0f5c1eb15550b5616a836c8ba7368c55345ab8d3a2aa21bac1a7124908de1ba823680e701cc54d458f902a20641f8456189ce243a28ac9470b1d11be4a387d681b711bc06d448f94f22a82235cb8b1551119e16b861c856b0ad4553445194b62a9a1f7c56115410f9e32d8aa8845f08bc55443e199462a921b2c45103762dfa0e0c5151555025e36a8b6080c70d940e0809700c50aae4e782aa8117022c55240878886021a1e3c66f15350b1e1758a32858b225451842bf91122d32113c1170f95087620885aa812302446054023803a00642c2401f8046007c2c241ef954229f451b4145828a2a6c32a892f057e29c440c8bed1549072610e8aa4828b0afc0f78aa905d20bc417783e707d60fbc40c82c5028a15d455482e9057e0bc417781ef07ce0fac1f7881903922de40db80750b52300c55341c994fa089c54d82610be224bc1e587fb0fea31bc40382e315e5051654d85f1125e0f2c3fd87f516a609841638a7d146e27942f8892f07961fd45a98261078e05142bd83e10c9a1944483890b0392119a1f0c24310f22b746008a9c878f24bc61e83db15e6090a163cc6f07620b8c579893c858b075c54d42bf95520bc40f782e907ce0fac40c8aab1616) (ReplayFast.packedGroup 6 0x71e2738aa7134613bc2748ae7060a17b413786df0452071c28889fb123a18043dc87b1043a027c3a742299b122914458822897cb04145f24c1588762aa2604ca9f05c62dfc59289db1432223c5b28897112a0d845fd8be59552300c5538127060a21ec3f1885500b22a1415a84d117a2121c210842909da11ec62c854113462f9405c80070c012fee36a8bfa98031b5431d4bfb8f6a12a25c9c9e517a52dfe5548db113b52c964ed8a9f164a2d9c54d8aa905a21842592ca9f18da300c55443cd84820f324edca9d13b62aa46368c03153d159e2b38d5e93b72d9c54e8897112a2c642e88b7f16ce2aa459289da96ff2a8449680fd15352c960a08a9d153e21ec6018855154e1f8c59249db96ce276c053823d035e09bc2ac49db89622a7247cc0fb126d1a06629868118a11be637c8a9c866f279c283833686f709f41bd48ab8d921b644f48a9c8d9f1ad42a4452b93b614aa347c9e518521a94169463f83622e4a314c2dd0749151e00a800d009a19fa21dc35d158909be5548a9b04de010c1628aa484df10ec54d86570c96193c1e182e30d9e09bc54e863f154a01642b0894088772a6c32b835d087623e4325868f0d6e2fec08e82e311562a7c55280590c52300c43d84870a8e15045bf88550cb6318454e4bfb9536010c1628aa48d1f2a6c5fd865705c618fc54d87470cae1954325864f078623e41ae843b153e1a3c07d811d09f6115c2148aa50822103c5f24bfb80860b145524be580b20d74601848716fe150454e803b024e2f0e60985110de518fe1ae885512a218fc030417f81f6049c0bf86e509ce1bca47cca9b11f20b1455248f99676192c02189430951122620888f907ed0b0e24482c297771e8c5fd44a18ac628e4250853a891b24fc2464b55858a0b32244c09309112a1e0d38a86967b223c1b344f18042006411e85a100da068434242c9859213c24e0ca4b19e5101632a8a7108bd0c9e54e8ab30d921e6c19382d30baa10142e080fb09d21222361c6c3167a19aa4a3c4e7024e1a3220bc4e909ca214a110c221082d20c65538a3b128a27041698b5516011fce54d85eb0f6a20c214bc9470fe60a5c55e45e9902a17a25dcc9f305cd2e461708854971f1b643464b8b95560d7429a4a95802e003c0098aab0b5e28c23c8cd5918861eb43c849d595362a544ea82d287d3019c1f44b7f8c2231b41664a23824e288a5b7caa714720ad226dc2dd09b51aee4a286ba96c311546614a59849216da4f1c6a713d122d6555808916de22d2084c81905d2042246fcaa70d32240a2deca9d022e044c4e485d10b79080e1018a9e876738bc46f8e3083d73ac45548aab034e3b741d98a1f087e07aa366c7b514de2964366480389fe200a366c9e30d991c1e3838aa096a72a74093803d09de0f7c0b58704969b06a464082ce96972a8423a8b08969304bc28d4b43997e1aa453c4b3996ee351205cc5ad156a135c05c86f2965b2a9c02f814f173a31f2592c88f06c2027c34e83f3082217444e4848091a7234c37d48a58be60c8420f421b914a086a58bc50717c60aec25141e183c21922426c5cf109914a6222857b0a5207023edccaf154d1f3e3e787db0f5a378a56fcadf15352c0e49787f5103e217a576c78d125e0d745424ac994ea0df22edc3810fce378c28985da95832a9c3ef89a50dfd2afe0bf8714955b30cc69d4a8590aa18f253fc309181129e66638cda8dff1bfc55346af834e2a7a08cc115023204743a386ae81772a942b28921017529ce03a85a894c70ba45544a5b84ae097c55a4a37888a2514585493798322a9a264c5f1126e27ac20f4103902a1322023c1031842011a0cbc1970e3e2a72519c1a1047a1ae22b7caa10f6a15ba518caab114e0e3a516caa511061592506cd191a5d27c66eb86431ae927be6688cd30e521cbc55b49ed954e165c2e9405b8d92016a4ccc44509a118be67b85830c5d19b63d8866c88d72aa428782d708d50b261648673171d056e0ad8a9a93271dfc5ab44f989f22aaa4b8cb0b153d255654d88c9171e363a4a5c38f155519462f38650927b251444949178d660bfa082c105122d1af616685990d791bfe37a8b430dfd197e2ef85830cbd20c64f78a9a89ef2a7407c84f686c717c41b1475f87860b343fa875f1062106a44ec5630a9630b2158c9e709ad0a3614682b08083010416140e9945e227206bc0e901ad24d64f38c60924b0b5c611490f93921b023b4c27b1b39171654d87b50caa1712141c27f05061d72106ccd319a23484691820d0ed21652485c2430bae085416948af8d4616f23b2cc89041a1d9231bcaa1184618da451c78d125e0fda2fac5f5155a177244eca810aca238416944f98ae213e2444c04d08a60d1a43cca9b0caa24bc121484381f603e421547a7903213423d2c5e50e1d07be55489c90fc607bc208840b090217442018b6683df251444783610d4628ec42189c90fc6259c4d089a311121e6c3d387a51542027c562845707ee2a6c40c82f105de1e3444e8a9b111e0d845628aa1013e180443c81ef153d2276531843110f207bc54f48899536222430885d115ca0b4454f488988062d9a43cc9e10be20f2c3de89770865216653d8bf49087223c44a8361112e0b741f98a9b10862a8439f879b125a195c3da866a908f1a9c46c4843911e2fda403cb0f1896267a3ebc8191929))) (q (q (ReplayFast.packedGroup 6 0x8f428d40db84ba00cc11540c38546110422180a3154a0ba454d8089036e2de422b81a1080a2fe2058c5990fa60b32044c23d154a110422180a305d2022432f845703422a6c151851b15d2195422f40898342036c12e825f04ae098403a82e90882110c0518427081e02c405a80b3080202240618b78811309c404483f106be2ecc2f984330d6e110422180a305d2109c207840101120fc419882db0a362a6c1518aa516ea0c3455a8c2101ee15ac0f9841700fe2172186c2e909fe14fa07bc557156a308457084610ad63582044c4410886028c28d843f088a0024174808909e2134c43d84ff0d4e155c55a8c21176e03dc57084610ad6104c1e782ce81b7110422180a3016202d4059823301862de2004c09f15362c8421382e900120fc44b18aa501b60974295822a81b7068406d41e58f6a1b2467a40db85d2002462a842707e2258c1af89b109ce2a7427184dd17ea235c0f2825704be296c3cd80da83cb0ba40048c55084e0fc44b18271154a0d7c1b083f5082226c45ff84e7153a138c26e84e916420a8c5fa88d7047a1ed4364825704be296c610856b0aaa0c342e8803f01b628fc19380750c4e079467a84730fba064c05d4327882228f45528a9d147e311c20b832b0fca231c193430d954a2a7415586c90856170418687190e3a28fc0b68ae50eb61694195873314da1f94348832681b715542b584dd09c6308411e861d0aae036c078841305960f3c5db8028801306841518aa5001210145fa44c38aea0d741db42a3955615d415140099642274c00444178822100c5528a3f16f500262738a9d084e0ba44b183f10cbe10445908b0b16fa17c44f287b30c0a2f24272881513ca13a459082e905ca2a943f28b75082e0b9c438886f146a28bc2618008979321ec5bc400980122ada5dbc143005d173654e84e70b992e9e0db8b7895ff352457f8a14818708f40614b85955221542af4b7f95522154565484d9556069c36d46038782213430146398c72336c5e48aef15912dae2b18a3b0a692d8664485851a8129ae2c18b349247336c58683089223248c488890c83f3350458686488247048c0fc471192d625cc38848d1939229aa1e4c87f07920f3c01d4737954a292c39b462d91a21c8c31642ff8dae0bfa18eca9d13920c725a9c945080e2aa25a4c09f04652ce63488ab294bf28645bb459395421b5c2c949299592350218ec5d10639214e3f1891310a50c7e52f831e8bd324a42f44b359a163502249cbd1092631e22abcab51842155a4acca9f1a1a160c68a899a86cb03ac1b247358e6a0b324abc95712b21202026c04d0db50d8e54d865506c50c261848cdb17922bbc6cb4b258f62331c5e48b43162f32b46cb434d8f8a0d324fdc64714321f1c5bb89fa817302e454e4993912e264a09ac7b102692c0e6fc8cc494eb37e466b43ff9bf20ffa524cdf719ad1f3e5db87ce948b2edc6f2438187021f3a519c3811bc90d4e6968352944734b469d43438686340a50ec3431a09002e1a1800a862b0c546814a19862a3412323c3150015028605086468c9302843244a158142340231cca750c71185653a861486130c2431c49e389d2279c26c46b1884e1ac21bec9c906f903865a98aa8808f038402349db802a2c5a32fc963151d08de11b865e925729c449549c193c62aa208ec11d16050d0608a83408c8b04743224977996e2a82444c889155517be02185ee81bb08dc06e496998022a824a3c9c1154922be4a38aa89007200c55448a582562d82414c829155122665118aa8871f0e3c555464d94662a8210dc64d04351da65248ba68db72fcc555432d82360cb21efc3df155110e636d8aaa86eb10e41ba457d8afa2a6a392c9e711491b7e130807f0ce104664a78118820b068c082431f93ce0c7a28ac8130a29140e121876886c70d8c54d43bb902a244c0e283ba88df2a9436581c50a060b321bec6a311921f8c525896686a3206c44c846e869f205459a431d953a1e6c457409195520244550831d0d920d3c54d8091154229c418e86c90f361ed42348b0e869f123c54d431d863a29d4605431d955232b418b8315012234dc18e830b1a8a1b7c6178a9d049229d4656834f06fa2d4c65f409181222a7a1a6c7c713b502465548a19187e0c2454d80910be2027c50a873f12d229c43da8655153a21e44af886313ca2e344bb87248123027c5548a19187e0c2454d809115520b5c50c8a9b04822dac097851b069a0d4402c8aa481232a744b48090811302245524a1997ee2aa250ac091046309045a440919a72185418a8cab01220c741858d450dbe2e1412e813b046127ee6a2830a93b72ce41854977953a09045a948b1953e34342c187c88f630c2430a46df9a0a340465046bb953e34342c18a0c86a32aac4b48a9d007a2aa439c8aa70d762a9218ec00b1a0a1f1a114c5630a9607020c5c0331835062669a8189031635aa0e3ca9b18122d9c5bf8b2513b6286450e8a15111e2d9444b889506c22aa40e38229024e0164268895117ca2a7a114c1c7182a17b4554826f0dae1ed464f89e512be2a7c1c882ff0aea093c2c481b913ca1b5c1378351117e08cc12f8257163201642e5853b007e295418e853d02fa10744bb8cc8838f2aa457384ed09d2139c2708aa7163201643f186f5056a071c127858906a22a7c0dc8233117e15d452d85410a75) (ReplayFast.packedGroup 6 0x486022873f04ce048454d89d3058a0a620bfcaa5008a2a6c1338aa70242274c1628aa9153a1cfc1578b3b008627942f8894307261ad40bf42af808a1cfc54d8267154e04844e982c50531048625f8aa9153a139c0938a9f008a15d40e380590242094c4e088af0e8625f428684c7133e2b4c29d88bf007620fa14cc9430c75099e0228a9b154a094632a8a7108bd07d60fa8299063226e2102cdc11bae190c47a41d588560cc4562417f82fe1c520e8c92f0ca1011602281d1153e2aac2ba8aa9087e10620e8c2911549070e555897d192d011655484070089013641788370dfd01160228aa4809729a40e84045953a2aa4022812715560d740ea8a9e808b01345538a4b0b3e3a047498cad062e2aa454e8edd155634dc6e087e3008a39043f4835d1bae190c54f8575152a2d0c12888190c7a3ac44658429187e0c241a3844508a62c0410f840f1c1a070c70f85db1c5e08141ce804a84a32a5455585750fd20d7455387e31496094454a887b10a9094631e878d078a0d1c22284531602087c1e088570c4e0abc4a341c38d5e2aaa022c04d154e1f8c5258a9b15522a740938913153e20744978815008a070c0a28a9e8387094422282b51602070c4f642519226205432a892f12a62aac2ba83468387189c5348a6f1226195448288bb0d22099c128866c808b244c40e8815153619544978953009a2a9c54f87e314962aa454e8127155605145b68445160227b40e189e709760114092803102ce0542022caa908a620542ba8913154e1f8c52585af114e01f457f80450769070e5548445154e2234489892f0caa20544868891028a07443f18a4b18f21bdc42988410ba621bc0e187b896db2a9c4468913125e195440a890d112205143f18a4b1552049c45c8bd116da144422885d30626070c31382af128d27b65a389e7062520760268aa70fc6292c5548a9d024e143c5d388191036207463c89ec974f2aac54f8913009a2a742138aa90a1e2a9c3f18a4b024e10ac174859b168e16bc261c04500fa130a5a3caa70fc6292c63c8ac108a22d1a026caa9153a139c555843f0e8622e4178804c83ab07542524365824e0d945c2405b8d66016a051ce1f01452e2621382c718dd20fe24186f2814720fc0518e269493387c4008e271c1a030a051ca49014629d2391c5d907661c8a5c3c1f505322ada102cd6b040a2e6a5bdcce702b51e3e6eb8dcb1bbe0e0463885131d02387c3c786428ecb1d942ce4b5d91c6150c3804ad587822b5416947238e462ec2593cdd706062c9a25fc35d06c205b21dac3b5097d2d6e68a8a15164235225a7cdcd1bbe2e1a101cd2304063482160c13f028e0b025a1c5f115352c9e6c98642845b08b44eb8b0e964b2aa42838437115d2b062998c790a7e111456049198b3a1e7a0e8c9190ed1072e0e881cb109126e67508ea303ea2d3c4dc8acc9643007c6bf4b0b8186290214ac50708960a5257fc5750be62a6c1ae8aff080a14bc43d85ae9607163c42849f789d214da28bca4b0fc627cc48988830a2e27dc4774295824e0a5257fc2f102492b8661f830895bf0e8c1ba4ac79556295c61c49499552062c5ad40b1838a02c246fcaa71292237a103c20704ed1f7e3ef896692471e44709437b998e248a19bc8af13ca0f0c1bd8336946b1cfc55545d19a1a174454f49598f62297c5178a99195628544ac45db94be27ec6a285da945f35244ac429789d2139c5178297154d166e174859a9467356453a4a2f954e1f8c5c4461986061862061cdcb018517466a485d0945735246c340c3948a030a2d5caa909ca16aa4e9c89702d92706554843f158d254e1b0890d14e20d74555490f8d4205f2438c4f31d6218323e9c14702c6061c418474d953a0b2c49f847c809b0134555474b8f6a2b7a38bccbf01ee185c57f465f8b92071c515438585ee387c1c2462b953e34342c185fc8c3b1d2c3a688388c33364c5938b028bf3160c5ae45d19a2a17062c18c4c88c3118417b4465953a272438b8ab308ca0b4a2d2c6651c3e388a2cdcaa90a1e31822b5cdcb146514ae4878aa68a07139c0998b3e89ff2a743cd862a89c710441fa40e3801e229c07144dd954a254c3fa811b038e191226dcdcd0c3111de16e840b043d11ce273836e88df2a8439f88a088c32eec552442b80660b1c54e44178c9235045e28d468827141c61d43cf933e2c3a098c13117822a72193cb1913950c3654d85f10a062b7a172ca9d09ce009a14ccea113723a8a14ac4ef09b5064e31c8b43195903de65f8b248187364c58180a38f5a377a044c12f047608ca004c009153a04bc23e887b13810026051808900120a8c21382e9013e030c208840f08021364268850b09fe258c11e81a110f630845bc82e50fca064c54d842705d2027c044800909a2258c1f882a3154a299451f80f704e1064e34280750bf2171c6108c0f0ad615542ab8477032509c62018aa5147e11bc5b1807500022e9a07bc2e10c4a2de406dc29505c9030e004808905d2027c32f859a81472a6c00480890b360a8c55282e9013e109c4b1840507e10226220844301460ba404481b70d4e2a9454d8b790186036c07b827105462dd422282990342103c20088d7047a097c342830d18410a6620882db154a28fc2018299118e189c20b429983ca0a6419586250c8a0b3207bc4410886028c04481b716f2)) (q (ReplayFast.packedGroup 6 0xafc554804d154e1fe410f83a30e7e18441e182c5158e315c1b543a3843e0d74555436b8c220da41b58aa912661e6c15f838b125a0b8c1d18855133e14fc21a87251271087e0228aa9154a2a6c15f8a9f009a2a9c10f873f0c220f0c6018ac6843f01145548aa500661fe43cd8a9b057e2a7c0268aa7155610fc63b853912962a540e181bd0c7a22e41d584e908f20a1c430821f13ca267c588892104ce17cc206802c86370bbc4be831a881b00fc206892d1271147649083f28a2f10e41ab4503901e12fc2488e92895f3a1c25744f39bae1f9c32142519b82094226bc7af1d4d0de61bc880c897f2eac40644af97563a6a255ce291c75125e7138800891f389c71d44738c8e1f22238c7c50f9111ae32387c68017002c3e3444f8f8a1f1a226cedb104510ee76d87be88733b6c3dd44319dba208a215cedd0f7d106676e87ba876b29c455540b981722aa21cecb7b15350e5e58383b48727233431640f5986e2aa2023c0f5008d01462bb805086eb140c554436588e62a9a18ec74b1535044e089831c823b046c08e433f82361912196c6c315410c461768bb68247048c55042f7967e2aa2050c20701410b260d888a484371d1410d42af822e0cb2123c619164d081e31c8a14818f05e4123825b018e081a026c04d15510ab658b85d0826b04d466d429791921f7c169426393e623ba0c5c5130ffd01360228aa5055a01141318aa5052e111402687e314960ba4287818b18f2168c34c8a9b057e0abc019846b15390abe3f485990a2d0ab6555873f17ad0a5e21f8aab0e7e2f5a026caa5008a0134555873f17ad01360228a9b154a0afc1318a9f16861fe41568127052e111452587e316021fe454d89331032217c1e289e110e621bc1e0839f0c4e18cc4a383c7123e0b24026429784ce262414b82db10f616ba105c87304150ab65528a9d05210a6642287da84c7098c2cd8a9b008a1fe44f28b4304cf24cc20f42639536011454e879b0d4616f45528a4b057e00cc49988ed0ff2234439a8695168625b420f425d8df228a46da405580aa12ac52842519b9627c4709420b954e232448783c083ab13a426b40459552011454f825d0276235a0b5ca9d02f2091c4b2405594a212bc069405184c60ab2022c05502d61a8c02289451476014454f8aa5052207bc468897508720d741ba416b954a05ac54e8055008a082c54d82671552011402880551536141c5338a710fc6049c4a28a3b0f2e1dac5a18299089e075416282510ea21bfc46f86f709d2206442a8a551ac90a6609385070d1a166c27482510dfd099e133849f058a010a133caa9008a2a7c02880551536141c3f1816b128a28ec3da849f08c61b5c5b3826700b2113c21c8975058a1bdc5c8894284cf2a74283849f0dae2d9c09389450d1a13a437f82c512ea250c21c82e106c909464bc896f19ce107a105ca9d155201543f1816b024e01144a28a3b153e01442bc85070e7e197c4ba898d130e1d4437f869909d22a6c346833f089e113424b827917120b6c2f6852d0f1a107a0b5ca9d164a014202ac05115522a9c21b8a9f021615e4283820b027204f4198805509b205ac390420b8a0e14fc17782f10e4105ae4ed847111650156554813d154e2a7c177872080a3011439f8aa915360154028879b02d629c458786570add05ae54d804500a21b242474051954a01145548055153609440288657161d014602a8aa9008a2a6c54e84ef04a20b74133820b024e0a641ef846b161e08bc04e8b43055e1e3431e833100a205ac37942af94ce29b43f189451476354441a86ff105a0f1214ccaa9008a2a6c54e8267041625143f18b6f1476049c39f889f0cbe293452986010ed22adc14c804515362aa402a825105ba12fc5614299858a10c4493839313a60a62133c88b00a9082e02a888b154d05fe3f7886d0621015602a8aa4824335ec0214055808a2a6c02a82c50242100c02141219536011402a879b0e7e15ba051c00b1161015655282af15360114162839d008a05fc15789450fc62dbc51d8b010242299c54e8a99195a2a6c69b8c2f0c72279461f83971d260abc2cf817f1d02099c7208e1f1c1a01546eb86431a6e370465683170c8e011454d812114761f8c31c8a190f8e0dcc3f3851314be35141028e2710022f1c4058c710f6a25145b78b011d62299c5368a9f1b961e3c4f88edb0146384c2ba8bd51c462eac74c8ea90c2614741ab84f30c1a3a9474b8e8705ee38d45cd82b70c821c8c08086790f2e1d842be820b00fe069c0f943978ba20d646cc8d8512790156022817f055e25143f18b6f14762c0474081211d62299c53682671c8232b418b8aa9153a049c54c8dc1153634dc70f850f158a10ec0ea82e90b362b041b08edb0dee14a402a8d991c1a30fc617830906b227ec4ac85d10702030c2898e2714922f1c50f8bd50f6a38e471783b3173619043918397059221dc3cb876082ff2aa454e8a9f0e8605fa1cec49f00850abe5548a9d153e2a9c3a1817f953a049c23e87208243048455240e388aa038a090c17f008a2a6c1628121093e010a090c045055e0b140bf87e3128a04845b7873f153628ec32f8a53149a2aa454e8127113e18043b48431156e249c1c989d305310e4e3f18045128a2aa402c8b43033a0f1461286fe855f099c25f8ac5155104860228a9b02fe0b14090849f0085) (ReplayFast.packedGroup 6 0x17c42ec82b70e36175443987cb064618243de89c3139e0be227ec9b706f212bc0dc843f0aea2b4426585030b8e14f42a98ab90fbe13643db84fd06ae3a4c411427186460df210dcce10f3e238c3b240db953e036c04f823d0a35036e54f8aa9013e08c454e821b154a28fc447829101b609c454d421b914e2df454f8aa9013e08c454e8aa5058a2a6c4f286050435036e0a182e10c4a2de435380da8437086c5c6467984c219320f8cab319ea164413081f085f32b3417c448f9c3e29042478a9719c2388c2c286788957383455287a309562f543e08bfd113123be5e3849086672acc169827d0665234e4f283cb13222f4a40dcdd718e22a8c40d47f18c6a1af234ac71b0fe117066868a9f11a61702047ce1f1c1a123c34a402b811e00aa472c59f0fbd087e70680c3154638345528a41091e087c15b4323953a175438d8a27064522c66cb883e85872a9c27380f905862a0a191c323153920a64f28408882f02ac55642078f72081c00f8a771afd078665f8d9703c205a420b40ab916229dc05545d386a2174c0eb86bd0d8a0b8c24f84531af102be54d892f015d114641484510d8a111458048df954a244c44287e31496237c4a787da86033a4c2cf8300841f244c3f1820e8437086c5b143238baa0c8a46fcaa50b2e0f8448987e3155d235e52589130fc6311240dc8d70c851f56489881b0faa0b9a46bce1f1466125c1b58bd5091e383469e48d381ee32fc54e8cab0d52365c05548a795521e2454f45a597aa0dae5e3836a895b2aa427684e11ad612b44534519966e169425544919d26146415b8490919b0c244fe48bb828a2a7a435c3c110d522c661f830916b62a6a086cc3f15363504590810c8923290424848af847604bc5a448a98d4e24fc06b48a596f2146a1b5c821097e0daa406cdd70606203240ec0c30a262f1c405844d103a0d5a17ec0c30a262f1c405844d05fa207621c87df103a2082446ccd90c851c965ea8cd9114912464058490814b144c7118a41178e26dc0528379895e0de2248c44d17aa22341ab436b8fbe1ff41b5437991320de474984910e49229e4db84af06f1229671189b70706226228bc7df08710de61bc85169133347c407844d06ae10e43ef87ff10be2a42446c86f0871145e22687df0a2d21de540818290eb2f54437c8210fbd208e548882290bf167c741400b8686002a429ca1d001521061bd8a1c907f28ac2e08b35144520765ea8a41091e191c40e44739a1a2a7c2c18472901b1f1432147bb9bae34fc40644db89b6248a33cc67919b10ffe3dd8c3507fd20de4f788e519b9176e6eb85da906b2afc384482f89223a4c54846058c0a2cc435248239d4a21c2022c3591a1a2a7c09a85d1046e34e40228cbe903b136c4918e22841b28bc106899a901b28cc321478f8f1e190a180cbd50706202c218830106ad2006752861a8e0328ac316430190421f7c20c40dd81ba1c046e68300888f004400a844680cb0d7c0d6806485b3185416c819286f703dc3d8837a88773aac21d442b9d5610aa3ffceab10e9186e755861a8ffb3aa421d47eb9d5210aa3efcea910e91f267448e968f8f373452244319d6210c2226ceb108991ede75887b6892f22a424b43ff87fe125a289c513092d1f1645487fc8f7f22a43ff47bb87fe1ffa103c20719411ee66a48ca08f231e4453a47af8f2238523c7cd591c291a6e22284d08a7329c41f8411f823e2a9a0fac1f515350c6e1ae831a845b08b455441f98a722aaa0dac5050d3504360fc81e0808f04340234129836a04a2089c1170225038e00b80e28ed70ddc2794735869a13ca38ecaa51496335238bc7170e691c6638c871d167104d609a81928def1e3423c411f8fc628e437b41018202047a3b4caab14ae251451c8887038119ee5528a390cf51d862138b828e97075c54d4745840e345233cc5d11545098e33c8aa8841f083c13147359a2a2ab2392c59f154d1be652385dc823f03cc08f427f84fe366a368c06f18e517f667b8ab5042606442fe46c3806632b2357cc0d05a51a6e4f38cba8a1b006454f8021122a2b8c67d40518a1a01420bbc5e702ed1a6640c881507e114e621f85388ae30af42b884a28407080c62646959c46190c66c436591320ba4554409388861faa020caa7087e2a741b286d10126139c07c854b035e04bc11d80408cf324fc4f4466d8e5a2eb2306ccbf0c190cbe15b8723065d191e67b8a9719c2080c5b0464595522aac36d8951138116d62da8aa88c5b266c53583528c4f190439189df0e1918660ec869a8c27142418641f583ea2e1c493831c8c1b2a7465586a9125117b642a82f68bb72d3c70945bd93ca0f6c5aa45a393ca2b722cdc8450cbd15de1308be88a531acc624447999522a6a206c59f097d0ff635b87ea832718540c943c3943a2dda1d5cea3137a14621d1ce0d04090dae21c835685d70bac1984337840a290212cc23904b10be618c82d285b30cdc31c41c381a60be463d416d88160b641fe404d954a01140e18883009a2aac538816c809b01345538aa918062a7a19bcb0d14f1087e71182c119b104d61848b0d0269070e0268aa7008a2aa454d8aa5057e087c54e8b2509ce070c39f8a57110e28fc36e8949117222bc40c89e70ff232f413388d3066e33020e1caa9043e2a74093804d154e2a7c55581c31381087e54d8045154a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9c6520880b17aa1134410851706ad095e20c8356844f0114550804d197e32b461f8d9701ee34dc11342538dae2f3a120caa3011d08e616e8636844f343420b421f86c2223c530421b843e2f520f8c1590be62d120e9c0f9029906fe50182eb08ad06e615b8bb11a4d05de54d87b508f104a644d8ba5069d036e11c8cec81b306a43bc8d768173206440a845681672a8c055c64307a60814520872480fb086c61a89b680eb0b4c412817680c72a9c4a687c2808b2aa404f88a7153e036c02281b90252090409782331536095c12f806305d231944018aa7093e01d45528a4b0fc61fa4213835d0aea114451b85970156303c0598059171603641dc8b070ff601f41138af881672a945538bd1167a237c4a540ab954a0afc5538a4b093e0d4432a88831226235c2e9859912862d1c2f189e7122e0e8203ac0451102018e54f8045037204a41208aa9013e04bc119825f04ae2a6c06d806304a6270421f84e705de0bc434682a306ba15d45698145037e2a9445f80ab038e02e424184c680c7229c06d8aa9008a2a7c0948a9b17f617c44f281b90482027c097823304c22a9c0f8806303e204a41208aa9013e04bc5cc81d30799018e0eb835d0aea28dc5b58aa50fc62c04138881905e209f4451821d00c62c045528aa7038e221451e829904162b5431288510b9e1d7a031c38f152a2fc4260831b00fa018c03a80b3072e2cb42ee427d953617c44f283131af63442138c8a710522a9454d8bfb0be2279404f850908ae13ec20f88570fea17d402183270cce189411a89d883e30a44552412982522a7454f8aa505460a42094ca9d153e2aa40948aa500120a42094c8a7153a100c02280db04de1cfc3648a9f0372027c26e89e509fe12c41668aa5147e071c31289f90e6608fc1e08575153604a43da869510322cca046c08d153504a64f285f10a120a740f8408d8f6a184a022caa9008a0ba40948aab0c42036c5528a3f14ca070454f873f00122a9c3f188b517ee027c22b8be10f0a2a6c45387b5154a2a9c4d7862510ae22143e9808d147e17c41e0829913ca350c2de876f09d225cc6598b70841b124c0dbc9750de904a654e8aa9008a2a7c5528009052101160948e93155209c409780db15561cfc55288b5091e0b14453837d1c3e28fc7068cbf153e027c54d8c3f17f6011427383e7041a2aa4138812f008a139c1f38aab154a0b1445380db15362fec120873f116a2a7c0db8945058a2a6c5fd8043060a17c43da89e5147e1b2415587b30d460e7446841b7836e2064178827d112e250c07e803f0e7109f653e8aab114e279451f873f013e30b43c28d430d6e123403e835f00c106de554809f09a2115c2368b71025a02cc0db86a6841b3a0c0558cad1b2e083440c82f104fa225c4a180fd007e1ce213ecaa9025e139c1f38a9f14fa2a6c4f28c2d0f0a350c35b887b0919083661f80f715560b1454d8bfb00861ed472089e509a208341b0889707e22c644a186f6841b375c3218dc1197e028c1e187cd0fce2aac18285f10f6a27945548c2d0dba1e145338a4d04f6350c1c8897313162ec4751841f07a6249c1b589ef17aa28bc19b40ab89ce229c2f887b5025e09044f286c90f36184421983910b7a1adc38f86ed0dde0b8442181a102b200c424640459bae123c3218dc1114e32fc0518c3f01ee0f0c3e687e701b62a6c0948e9304e22aac39f8aa5116a39041be8e1f1c1a34345538e810522167c6568c2f1b2e02ac1068c71040a206c24b836b17aa29047178e31152e338447185430b0a0112094caa904e204bc5558aa5091e0b141be80db153e229c54d87b504fa139c094843707ce0bdc3d3868d16fe0bc424d82e10a5a250c3c688d284fb229c54d8bfb0be21ed4554812f04822aac55282c50e7e22d44f28aa704fa25143f18819050a225c5b3894301fa0bfc4c8897b083620ec37f4285954e1f8c5558945147e1cfc4d68c2d12ea263c3c2883506d909c606d8aab154a123c162837d1c3e28fc70688a7153a32ac27f8403050a2aac54e84030f362a9451f873f128a09c408981ef04f208fc16687870c3d0a16741828515361b244f28aab0c22350c5b38983131e0702142cdd70c86370465f80a3062e1aa453c83c30f9a1f9c55582ab08061b2439f88b51c82279454d8c3f0f6a17c418287cb0c221ecc6cb85bd127619045b38a2f118e0f4c10288ee84fb229c54d85f1154a1f8c51f8aa9013e0bdc22b84e906461a844f986c1088a0a1413e848a8647215c54d85f1154a1f8c51f809f05320d8444a889707e20c8c3c688170bea180a14cc857154a1f8c51f89af05ce189414c448f954a036c555873f1552027c45a8b0e86fb075c54d4323908a1f6c1664299902e0a6458c40db81b62aac21e8aa902862a7c06d8aab03720e3c43d85ae84e32a744a2827115c9036e04f8a9f01b608f428d421b936e0f54717821b1c6109c62ea837c81b72aa404f80db0282050c13882e90ec109c654d8a9f15520504138887b10a909c65548a9f01b6229c0eb8e0d1a72027c1188cab062e32fc54e86a914f227ec1e18d4509e6387c5fb82050a262a941488963117e37044f285f10c86375c0a0814316fa390422b83f1081e215c3c68429083e30fc3f78d970b82123c5518bd519b20e0c7118323154a2a744a289c903de221413843239d0613f44f28a9d0c0a) (ReplayFast.packedGroup 6 0x6bc044835d08da01041748a8f100612f42078a5b153d010654d85e507c6073c0228b7d087a1e0c1e68a9d008208240f48215047a027c0a3815d0cee02f455287e3042e199c5468c2f1b3232fc61f8cad069233dc3d88315026a2ddc30b8a2b0c5a37042b58e0d018611ac1bb87cf0dae1e1436a82c11bae0eec5518e4107fe336428c8651154a027c40c8b190172270410c823508223a0451e841b0601085e1ae809f0f1a08745814209839e01145be843d0f060f3402080891536179409f814707c6027c2eb86df06ba08740d9820910320b7442a83c1154a27443f1866110cd082654d85e507c6073c5be843d0f06175c04f8508839f2a6c1f181cf0f962a720e7ca9b0bca0f8c1c881cf1b62082454d85e507c608442eb86550fd1073e6d8812f04122a6c2f283e3035e085c10881cf063a194c1118a24842f2a6c2f283e30721082604f835d043a11e4097878d153617941f1804507221f2c104872d042e01044318699154a1f8c428447995360f8c3e58a9c81130f8c0d7809f15362fac04481310f962a721f1c09f07c62a6a236cc3100b2159a228cbc31539108e4a289708837144417b441797a2322a201cc8b071a0fc6274830687c709843da83e287ab2b140eb41cb8e36072c1c84185954e272449b833d0d3e06121e6cb7d0d9210f21e2c9e70a650ee632c86550d710dae0228cf7153e30fc3d883150d76160c686823d133627f404f85fb01ed0d4e6c9864281db14142924093828206ac5fa8a9b047a027c0498c5d153d024e1718aa515560f1416280430c86375c022823d0772027c0a08c110ed22fdc6e08e41187e1ec467b831508d6167c0d58cbf01ee2ddc3e687e701262a746568d9706a606ac0a0823d013e30440498a9d0be2279417182c50086251400b800f0026110c3ce80ed091a139c34680c50a5200fc35b849d130a19b43a488970efe2dca1a9ce8106a61d2402280eb0b3e2a945558cf7153e225c3bf85831182066c6868e931a8e27f45178d4106d50d4e0228a9d01d632b43218dd70f6233dc18a846b16ee1f343f385f1154a2aac162814105c6250c58c80fd072230bc54f8d0d1826133c0f087450b0623041a98c731d26206a049c5f113ca0b8c162804313921b2430884330f9611d416686b70126264a1e2c1ab0772027c11e81410466304455287e3155628e42138ac505d20fd435583610846103c4428acf153e1e2412f8009078a1b241d043c5953e050402281ab047a2a7407581e3100630821dccaa5080a2aaa1d0c9c90f962d5a1cbc309197e1aa4458439393922f64362437d90b22a82191c41106462a921b6c3d510f90dae639881a869f2a9c51c89c906450cb617788b286472a9c3f18bb8863308145208d310b490afe67b87b1062a03dc5bb8cbf153a32ac3548d970e0102ce6eb80b284e31a2c694827085733134059cdc10fce02ca12bc6c904ad0a1601f8a9d04920c8c60942578db220420a6ca9d09de00f40a6423991b6237466e42039b82375c70f8e0d040a144c5e3880b089a0d5c21c87df10422f541018240841f2a947068627164e0f4c142420b8ad638345528e1f154628cc24b824119b22f5471184ab070622643c989b71c5e38c4670872319a62d720fcc54b0a8d072670f89b707aa191c48c404d808a013455041bd8a9607e2058c82104ad022e4e08a9c8097012c54f40858fbe20bc3ff404b9552012c21f80451542021439f81a91295012e0228aa1009a082c0428aa5011615d45538a4b0fc62a84025873d0e761cfc0d48a9b0caa1ed41ae8427071e111415a8b01016229bc47f8905107a18744aa89028163292c3f189131542012c2cc8a9b0caa1ed42c981c5121a20f40e489310161022e5538a4b0fc6244c025873b0e7a166454d86550f6a220c15c8a6f0eee022c516861d0d7a24dc3f985eb137e0a3c1c84085808a2a6c105808506da2132042c04515422a9c54d820b154a08e415f849f0b2e16642ba8a4b0fc6012c48987b50caa228454e82e9084e2a541ae8085088a114c15a82d5133e2a3c207834f14de23fc48281c910722a044aa836b065a1b6436b894310062d1c6d4850b06f902161ae82e915422a9c54d849f0b2e16642ba8a4b0fc6012c48986550f6a14bc0de831914de23fc48281c910722a044aa820f154e1d541b588ad11da2f7c04285c2841f0cb436c86d7124a1b14476820e8633165c52587e315421ed432a88a1153a164c4af8b090c6e071436284510fa902c654d80b1059a36a416987fb151617941d888e700fe0c64338437d91d62a2a1a7caa714961f8c15a8aa1093e165c2cc804b122619543da8593113e1d3c58481c50e3a244448687551262202215fcaa5154e1f8c0228aa10096013454d87b5057e220c3668351069e250c2f5832d07221e5c1c981c884732a945538a4b0fc601145508a9b0f6a19544508a9d041629c402c81c712be08e4362845111bd0db621f8aa10f6a22ac3b9436b8eae1d540be420b808a2a8454d8aa5080a21340228aa115361ed432a80af0be224bc40a8aa7154a292c1b5844504160f121b5c04515422a6c1ae8aa5080a03521a7c49f0d790cde12387ad1b250c9e5198d130f210c8e573814c84af1fac548825686271fac12bc80104ad0bae0228aa10f6a11a458742a3955211542dd42999a3e1f7c54887b71d4a21c41ab4285978e)) (q (ReplayFast.packedGroup 6 0x21ec54d88550d4e0ff45e9402180421aa454e80251556018466e8aa500ca28444ff80ad01f603e41c640658d522a740308d47017201945528aa9025e33740128aab013e334408380fb029603e40758aa710aa28e44cc84571242088a083c6a9153a01846a3804503362a7a056c6a9153a01140308d4703362a7a030caa90d522a7405c8a9f00420094555812f020e35dc5368a670f0e1dd40568aa700c2158c04f8cd319a21ca43978aa501261f8c3488149154a2a6c1b0887b10aa2a142f8878d01950526399823f04aa15f2083c1a1153d02b605681a1153d02b65548a9f015a1aa454e812f09ce00841f38d770eea1e1423e8a9b10f6123435b8b9280c30bcc0308aa9154e1aa454e823d008a04bc23e82c308821a9c53d867e80c32aa455287e3032205bc05c80251556027c3548a9d19a63344394872f0042024c0cb8021013e1aa454e812f154a0094555823d008a334442a82f105de06b403381070cde076c0ee8a6714da052410b80bb06c201840f38a9e832f2a7c1188a9b0eea1e1c5338a6d0d22319c3c685f1048506460128aab14722a9206fc56311e609941f040b9804202e453880251555036611c821711c227ba05cc09f15521aa454e8231153d02b65548789153d00a65748aaa80432aa40128aab03e61aa454e812f154a02b454d85f117ea1df43a38749153e2c6443d802110aa024c55382c511e21ce2010c6a9153a04bc55581f315362a945fa8405013e2a7c11d82330322334c6688197004231540148aa6804307cc0e786a9153a04bc53b8aa500422aac0568bf50e8e1d240498a9b01b202e458c8a9b155610142f8827d0b7a1e3416d8798815b1aa454e802101be2a9c4f280ad03e604bc022823b0322334c668819714ee027c5fa8233046a2a7c5538443153a04bc022823b09e222741614235953e1e2c12f887b081221541044029808a08ec12f802881bf02b45108aa4815b2aac0f980211bae1aa454e812f15de011467b834300162a3453b8aa5056e08ec0c88cd319a2065c443888f06c22d9470f8e410d3a027c5fa8dc1046622fc3218261015a282c54f86bb06d6097c43d876b18e22a6c01487c50be22a9c7408bc70fc6024c42a8a850f1a38340658205041a1242056c6a9153a04bc11d81f315562a94447809f04660d8445f819119a633440cb8a770b9211140568aa50b92251455540ad954e03e439c84e713ca093406280ad07820bcc161855514b62a7a056caa709ce111445f89ab07ee24843468c4f01be1f94056402981f209342ab40218042009455540218d522a740978045154a08ec00f8023153e068411a8563147200a4553802108fa19fc14f423585d22a7c5528235154a29943548a9d008a29dc5468009154e1f8c2b288851a8e0b4c0cd82b301f625143a8429f8d4e0b0a11ac9211226027c22b4223954e1f846928750842f08e441b421585660a7c36041cf839e2aa2104c45718aa34220f9c1a1153d07a647c8730839f1e2454f41af82621b242ac4015835e005c5558011002a16bc1c480d5153d06be5388aa1025e301454f415388822b2a09ac5ad0de5041e00680150bfd028605083b90aee2bca05fc4330e26278c5f38ab2817309843da8a928143196432a8152811b279454d85f10f6a21e40f2408993ea17ba012caa9004a2a92039c5410ad214ec02c853480df2a9c4e489130fc6060c0c28901150100960128c03153d01061e8821d1109009655381af06ba02fc2988073153617c402089e5011a2a740978025017225144b840259c1a2a6c022808d153a36c455387e3195a06bc012835d017e14c40208073056e387c7408cf7187e1ec418a8b770be20f8c617846b013e0b4c6cc806f10f20284720869d0fd2266c102876b0a2629040448243043a2a040e38367153d02e60b7841710320ba456a408d954e06bc1ae80bf0a6201cc54d85f100820f8c54f842310f60e3c0ec81c705a604d40398041154e06bc1ae80bf0a6202e44f28a9b0be20f8c21181d905a62a7c1c781c7079a027c1378879061a023434e821d020d04d621e814115da0f42083c819069d02fe039835d154e2a6c05c85f100820f8c04f844508a611544f2813500822a9c1ae80bf025e01cc54d85f107c6027c083887b153d04d654e83cd17d22a7c43d857516f22154576895d087a0764169808d00861f640654107954e1f8c6d88455088a2a6c2d7885515da00c406582d303b2100a065c8790a3a17d205fc5631472129454f407386ba2a9c54d80b90be201041f181af02c601cc222844b13ca1acc4d385bf176a15ec3f187510ac628e429a4073953e2a9c0d7835d0a622a6c05c85f107c62a9c4f28a37134e16fc3f1875080af147c630402595360424553835d035e2a7c01280bf0a6202e4553835d07c6010454f8025017e1f8c02b8073087902fe222844b13ca32ea02bc18702c62a9c0978131153a1a7c199852a804b010454d80250c660b4c1cf817e804b2a6c012888307a90096020839f153624cc2ba895d0d0617c41f186670cd201140d7823d013e009454d85f107a1009616980050fc2316c01280bf0b42032c0f182cf0aca015c24483af03e501ce54d8933154e17c41e2827b0b7e01cc5e887d90afd02f629b8b8509d22e8408340b98f122a7a044c26f080e0c02020c0410f122a7a020c1cf079a2a74552809f16fa) (ReplayFast.packedGroup 6 0xd6c14640699472166a02fc01505a22a7a00aca9b002a2aac2028aa480571d1c4b440158056052c0158a9b00de00542f8892f0f6a195405781450b8a10fc55389e517f604741298a9f059a0d7425282190ac623ca015ca9b002a24bc03787b50caa02bc01285c514e200ac55389e509ba094c5a582190b5100ae54d8015125e01bc3da8655015e009445d84e7087e13744f2894104a611d43b940158096009454d87b50caa05140158aa709ce152c0fc843f01f222ac1b787e506ba00543b98a0508c62a7c1c38ba28057012c124802b0a9610fc0af81a915122c74539402b9536171403f88bb00de0584112802b05c60b2422a86b700be01a42918a0f0a4e2a7c460893505fe265416687fb0fee2e02034c02b08aa005c0078a31153d017e0158455009605840d4863f163a29ca015c1610056026404e899f0b5e06a402f8159154a2a6c2e2822500fe148c3a38bcb1255017e2d784cb153d00ae2e2807f11760d742138a8f036605b4552805f005602e45df402b80be05840d4835d084e22ec552846d0fc62a3c20785c500fe06cc25e822504922a6c3da8655028a052416d813300622bac01788ed0be6200c060835d154a23f40158a39094a2a7a015c8bb06ba171403f842710062a943f1840f123605840d4804b0492051411f8683159e06146d281df00d205440158081054903060608a39094a2a7a060c0c10d05017e0b081a906ba109c45d8aa508da1f8c547840f1236171403f81b3044a092454d87b50caa05142b180df0d06040c46282db002204cc0188aeb005e17cc4768803018223f40948da5030a2f7c63c815100be1484285818f160d030654d85d7018219f462f8a070ada0eda017c133005d05860b088bb0b8a05140af8165128611145528abc82cb114c22a899f04322a7c1ae8a8f0aea2a944ae868682c3057c2298455133e009454d87b5028a171445d877302c2086454f835d151e12946c6416180de2a6c3da80250caa15444848a6f14d223fc47b866b02be114c22a899f009605142e2807f11760d7416a81b3154a24fc2d787e305b62bac2f985d704860e4414586eb042211643d5842d0b0e0cec19c88f30b4e212c52189bf051d057e54d80250f6a05142e2815f15361b5436b842706ba058410c8c75153d05863f8807f1b521fec1d88575153d057e3b9815986ba035454f414b99d62a7a00ac43f02e222ac0d48551002a098a081ca9b028a2a94489814b02062aaa0a5c5c500fe06cc0a4c5af154a2a6c20280d5153d05160a2888f154905160a28a9b0f6a24144838aab004a20cc4b481c5154905160378a9b0f6a051413a84a8828b05240a28aab06c20b6c09a8a9e829307145524145911e2a9209bcc2f0c2d04d643d8394825323ec47e8322823304cc04e8aea8173016448d8a71110622ec553888514721a0c4678c6113ce02e426e85e9023204a205cc059117629c41378703128a0d443a4847518c2250c0da86ae80df01bc0a28a9e80df01bc43d8a9e80df04d4555806f08aa08bc09a8aab00de11540d8812719be04dc5528da1122605240af853280df04d405c8aab029601bc2d780d5153d052609b8aa50fc604d440a81270c8a22e45e88185126e144407d8c1280df0f7456c8137154a04d455580b900620b1c0928a9b15ea163c328806f0ac6129454f406f82b2102c200840f07ba246c3f18249024e111421f806f02ca13a427084bb02921bd40b5828102c226a415282f306aa0f2401d8a9f0402318a0b2c24900de05440a7816718f231620acc0d5153d052e09b8aa50fc604d455580b90492049c54d813b153e0354028884d034e15d422284530b5e30c44ae899f00620b1c57d8af5102a00ec328814902b2054421a8c58829313a4277806f12c904ee276824a826f04d40938645154d04d65528a9b0809041e12481270b7207b205cc35d15562a9454d840480ef2a7401d813480cb190c6eb8dc11c3e31c424b83a280c3221c0228cf7111e027c11e8e411c3e071c1b080210d3a2b1445f8dc11bae190c03084570c7a38342078c3f08521ec418a846b00ca02b469c83730172317409d82590ab6342c115853f026e14040b98e93042635ac53c8a0d13fa351415c4065911e221c1b080610c7a10a43c6809f1536115c4908ac50d3a22fc11e81c716ca225c44a8aa70fc6019454e812f1822114403b85f11286032c0838c5d153d041e2f88045153e041c0d08996820f16541c840779c823a0470f8a9d013e115c2078921025e11440c48e0d1bae190c6e08c3f0f62011467b831508d632b41848b770f9a1f9c1e98bc7154e008469c822b1a8a01dc1028a4117aa041c54e812f013e08ac22b892102ca1142083ccbf1b2e20fc551831919b23a4c71184ad05ed02e6056809f112e225405c86c7153a054c32e40b9815a027c54d80b9095219e454f40b9911e027c1b08ac5015a18f43c6845712422d9444b8b6716320b6c54d85f1013e08f44f283cb0fde2a7c3fd82310a36193443d87a9153a09845bc86a715660a1c3f285f4815b223c1b0863d158a225c44a80ad013e08f462e8a9e815b250c4f28a9b0f6a2f4c05686b5163102b654d87b50f1a1ac40bb4065917a2a9a030c1c700c22a9c049885510f62a7a030c2ef00c22de443d8a9e80c30bc4177837d112e22544a182f105de29ec11e809f046609844f28a9f0f12))) (q (q (ReplayFast.packedGroup 6 0x21ec027ca39128a1f8c4e488b905e20bbc305899d11a900ae2748007153a01645528041128a0094550826f005627943648a9b060a17c445b87b50e1a118c2ba835d0f421b84543839d0bed00ae040800719560c5c0268cf7062a11ac0128d37187e0c245bb8d4515422a9454e80330ed600ac54d85831bae38340468e410082167c74989a5134e366468689fd189a2c9c181810b034e013c02c808d05ba137c275857506ba0f3c2b380510512143403c818104b609140fd8277019a33ea085cdc10c862a8c61783ff19b20d64086851919122f543e883830f46202c071829918063a02040caa50082251423d808081c726dc33281c8809f27940038a9d154a01044a2804f01c603ec0788138809f0b8c0038a9d00822a940158025009e009455087b5153502fe54d830519ce3542027caa10d9228e40e3894504de0b142588475059a256c50488930d1e08fc30f400780b201045528a39038e25140128aa104de1f8c54d80bf037604ac003881905ba0d7418285750a7604143da85f1009e279427484e70ac211ec4f982e719162dbc07d89a3123e180439882f90d6e15f4385823f0e4e33ba027c0251542010402c80bf020a2a6c01584dd02562a940e3826f0562013c54d8059017e04142f8802515421ed467c82c8809f0b242f887b5128a1adc0278d7d1a860bfc38586f3128611d43bf8cce817f02fc003c0071412283c046835d0c7a1e343f48a9b00822a943f18059147225140128aa104de1ed42f8895f033a2f444e086f4800f02341ae863d0f1a00ac54d805900822a9451c81c7128a0094550826f18c2001c3da85f107a2042c54d802515421ed4046835d0c7a1e3418284dd00822a943f180591472251413781310dae2f444e084750dea197c53389548217279c15389d4800f02341ae863d085210840128aa115360c140208aa50fc6016451c81c7128a049c45c89c109da069c243856716de0134124812718c2232c45c8bd10cb6308423d8c59000e268c0f18601159d02fe43d885480b32a9402c40bd95361ed4186408d954a300c02f8a9d004a2a8402089451472076408e808c81172a7412482c280c7014c65f8d37159220fa020cc03154d00ae015804105d2352a020ca9b0056017c54e8c03004a2a8453886c9154a00cc0608063082a1ed4553844b139214142f880410ae20e444d48cf08083017c54e8025154200ac552803305d21b2460186b7017d00ae0128aa10082195c54d808b0d92018c4f2802a80c7284c50d863a8057022c0128aa1017a010454d87b50d9211a42f8870d0dc21ba404c8657013a2a94015802515422a6c3da86c908d21b843748657038e1d243bf8ab318062f9a015c06305c600ac56f8aed14020a841864063804a2a8405e804115361ed404586c908d217c438686e70dc21ba432b8aa50216018c0458025154202f40208a9b0f6a1b2423485f10e1a1b8437486570f4222dc50b8a05141e1d9c6018aa7073a1bf2031cd711402300c1ae8063054203f43eb830c8117010404c8aa5153a230442a808a8083052c54d85f1004a2a843da8aa5038e069c2b98c0306ba21ec55384a110aa010409e808a82972a6c2f8802515421ed455281c7034e15cc4608a9d18060d7455384a1008204f65528c03154e27243f180bd004a2a84364814a82732a9c4e4841c8217009405e805f153a2a8436489e5027902f608580bc81eb003400980990c5102f6094835d10f60cb458880bd0a0e08b205ec69310f62c4407a844b034e2a946018aa70fc621ec2b9835d0942141c0ea80bd038e04e40128aa105e2147c42a83ed02c22a7417180fb077a2a6c20e89bb0c22010c50d8d16821704a422581a7154a1f94283857318060d7443d8aa70942042c58782dd052a027454e89cd160a0582085c1a70ae6112c552835d0942300c553887b038e1f94085850702be0aec58881d50d2607a45a98855133e0c8c22b41618216141c2b9844b094624dc15d82a882bf2a9c2b9844b082626a45538b5314722e7c37a8a9d024e27da09ecaa115361ed4538865506c61dcc0158749103d022e2258a9d18c2279c0458a9b027a1e34497835d0c7904f654d85f11322107a09cc94d0fea0cfa045c9e5011502fe0128aa1153617c45af87b5089629c432a8773015e105450d86e1017d022e54d80251542057c045855f027a04e456f415f90f6057a045cd4302621b24045415f838e00945508a9b154e1f8c51c844b02be071c0128aa1154e112c2ae855f117203d454e813909d20004308854915da010c23a82cd0efe2a9c3f18b9f16ae25e42f3841e82bf350c2f887b502621b2436a854f0e162f4454e827f11822bb41e883c11576204c58c8043063a199c108821905a60a7439941599846350a0a5ca3916a607645cf8b57156625bc4bd87a4829322141d041458d722a4c0a085b082532a6c54f87891542037c2028aa4823b2a7c06f878915422a6c2028aa481bf0474555870700be2a7406f8129023a2aac0de8a9e82532a9c54d8611154a22443f181c511da0d2a06fcaab01be069c54f40df80be2a745558707154a00cc40a811d0db62a9c4e48a9f0aea0354252895d1536111406f81d1030504761ae8aaa820711d455540c18cb2017c54e8a9f10f6030432a8a9a81832a8405c823d03422a6c00080a081732a8411e88a4810301641ae848680df) (ReplayFast.packedGroup 6 0x9469b870708ae215c5528e0d03ee1f8c0158481056e00fc1478e1f0ff20ebc1cf81b302fe16bc58882d3005a18cc2f983c7083e19cc33a825513c2277437c428f8c86375c6e08cf70f620c5422783730fce0f4c5e3880b16ee35141028a4117aa20843ef8230851b15d454f428b901609fa144c86f046506c606f870705ba102c07a835d0c7a0fcc04e85af02e22a94233824503620e9c43082fb11710a0651983531546383c0198dd684ff21d4119427784220c6a11ac741008a2a82107c20f046a10ea118c20f04621ff2119c20f0466113213ac91309c5032e0658aa4807300e4552420d92fe0832103c309040d01060208aa8820f041c54e422384462a920a2c145154107860f0860c82a7054c55440ed81da2aa206dc1a101b509be4188aaa84cb01144bb411985e20462017c2ed005d02de05b8aaa84c70da4223422b808a08aa12dc04507de2aaa096c23d025909663e98aaa826b0114278409181222aaa003c35d000e04d2129caa1008a33dc30a8314849732ac1cb420f84960d5a0fac1f5041d093e5508b7917e9092e21c8007083100560038014848b001c00a40a7814e2aaa01cc0391555035e06b8aaa81d303a4555400980122aaa02ec05d155502a60548aaa819b0334555408d811a2aaa05fc0bf1555037e00380de827304e455540b1800e02c2034c0691555087e10f8aaa847f001c189423b85d62aaa11cc945155508d6003842a8467001c2184231800e1faa117c67b155508b62de8aaa845711bc5554225800e213210cc6cf1555085e5b78aaa8423001c54a41eb800e07aa0fdc007146107e62028aaa83df07bc55541f3800e101a0f6c00709f107a61a08aaa83bf0c1455541dd88be2aaa0edc0071111076660b8aaa83ab293c55541d18ac22aaa04bc0971555073e2348aaa839331b455541c794ca2aaa0dec2c5155506ee51e8aaa836b001c61841ad800e325a0cec5451555066e6238aaa832f2fbc555419197da2aaa0c7cb9f155506265b38aaa830f2ca45554183800e129206ac00701a9060620e8aaa82e722dc5554171800e0d1a0b7c463155505b65268aaa82d725345554165912e2aaa0b1c7491555058644a8aaa82bf2514555414b94ce2aaa0a4ca6d155504f65a88aaa825300945508a9b0f6a03d416e85af074a16d432b830c802b00541c78a9e802b2aac16e840b004a2a842298455133e115c0948a9b002a20a43da85f10b462a7208ec61514be1aec0c98315009a33da086c7b51535042e5558749112e30b2078c93f1655029e55480330f6a1b242f880a6807338343da80e90d92298c0038a650f96181401c80f1154e251451c86cf135a0764169877f059a17ac17f8c07021500e655486c90f6a1f2c2cf8aa700723602078ce0d01e23a4c5318a650be2042a06bc6c9149e18ec06b804282171b243da800901d21dcc72087cb0c0a0adc30a81930d5232fc69b80070b020e440218a9f1a1a0f0c4fd856f114235143758cf71956160c306806319121f3c3e3833703162f1c405844d06ae10e43ef882117aa290470f8a57073e24cc3fc86fb0c2216f431a87ec81e31b243da80090f960cd406640e988ea184206bc3d90d6a1b842c840ad8346035a03cc6e10e290026554800900ba2a6c32a845e80bb2fdc162807900ba02b404f800908ae104454f8789153627943648bfb0f6a09ec30885f1008601841c8879519ea0f0437486e7085d01e61628078819f2a7c43d809310a9017602e8a9a80f31df4647405d858a184423a82e90c220b1440c8a9f0f122fec36489e50f6a17c4044805d00861f2c352877f15a9002653880cf08221db43c2877508d22aa400480790f0e2d4422b881905e212c4162805d0962279454d85f100b62b54121877f11460b34171833080b7058c0c3805a819f1e143ba8aa900f22aa40678789153d033e5a88aa900121e1c258805d13ca1e143ba8a6714da1a9406787dd0fde2a6c2f88391083e249c0748494819f1dd44f287850d4a2d4455487870962017416282d300c22a6a03cc9e518521e2454f406197f6345a02ec06100f22d9a004caa90012017454d40a9954e251451c89c9110a0764318400994e22aa4174809f05b61d840038093154e002454f405d80ba002454f405d813e1ed436480330f962a9c3678b6700ba29c45628b1b14c61aac0a4405d954e25140038a3903822934529809f00660ba402487d9173e23244d0897312d612641d4808c80731b243da85f1007200cc54f8bfb0c220b142de8b67008611d4004877f07422a9a01cc0030066033416b801900360c9401c86c913ca1ed42f8870d0e3e2a7c5fd801d080a184416285bd08ea2d9c02182e10816109c2b789770efe115c1fd824f0dd202741ad8b570d4e0b2c0d2824d09ca271c07884d90a160c8402e80a9019e078a066c6c90f6a17c449d89e50f661c3413d830517f60aac30882c50b7a11d45b380430ade1dfc37486e705a60f043ee87ef1092247467e8600814f18442de408d954a109c1fa8b7510ae2a02045c657014e2a82003c007155102064e4842500572724015407981f60f62003c007153d016654e812b0115010609886c909ed00ae2ea8480800f0094550826f008225145528007153a2a6c01586c90f6a22dc23187a1034e27942f880bf0e1a1ba4370857518d617da015c02b000e2a7402c8aa50082)) (q (ReplayFast.packedGroup 6 0x1dac05a8aa1154e3a0454d87b5146a03ac12d80410222387c72085f11c1a190c0598b0f0476195c6b88797029207d2077cc071359032e065863c81d7010405681111c3e2a9405a8d83008a2a8451a81ad1c82013465f8c3f01ee214c3d88a9b1c1a34dc32181310d921b5436b8cad0312365c0758c3f009a32fc0228aa10d9232b46cb80f710a6210454d8e0d1a6e190c6eb84e709de3a046e08373185e1f9c1038d45040a089c5518cd9014903ae4b082f7038209e47498781037a0f0c4fd80611a8a1dac07783ab07a6174459380b3148216ac5ea8e810f8201ca020cc2f1c5e2a9471888e9008a2a8454d804d11c6079465680eb016a2a6c0228aa1009a2a940de8a9f10f606b41248bfb00862c3c01d809d06622a143c689cb02ee010412c40eb816a2a7c43d81111c3e375c69b8cbf187e03dc1e18d45035a2a5c6a38d970ba20c0c429876b0c86383459384971a1a33842a180ad1b0639042ef830f0bb614647118bd50f82167403e84ab06f23a4c7408e831182139c21b83750fc60cc45428b9501971e3406540ad835a09240228d37154a2a6c0268c3f01ee32fc05a89e5029e351442982dd1b820dcc17782f10222387c5508a351c821ed42f88e0d0c8606f40ef8bfb153e010c28f887b04563a4c42a893f01d604ec05681651286096c07e40ad954a2a6c0228aa1146a01343da8bfb037a010c11581df1a6e32fc61f80f710a637041b98e1f1b0638343218c2d029606a45528a9b1a1a01340228aa10f6a2fec13e8c3f197e06f4021822b195a365c54f86431bae34dc07b88531b820dcc3f38e1f1c1a231c42e80ef0cc6174462980b303622e6c35380ac8353250c07ec1b9185e03f20a7c04d197e0f0a088ca9b03ad03f611380b2816b279408880fb06ba01340228aa115361ed42f88aa50b7e06a421f845308aa083c553899f03ae2fec13e8a4b0fc60874451878d0a122bb426684c105c202d43fa88650782130c54f40b5808a2a8454d804d17f62a7c4a180fd04ee00fc05a814e835304441ae8aa5042606a431e82f105de07ec54f41a9809a01145508a9b0f6a17c42df878d1356107c436890b0782192c1e882931286010c1368d42819701340228aa115361ed42f8829b02ee195c065411186ba39040268cbf187e03dc429804515422a6c3da8e0d154a34dc0eb8bfb022206a411a824503da0f0c222843f041e3a4c6a2876b154e3a044818cad040a292c3f1859f02fe269c6cb89370ba209f44e28cd119a61ca4673411182222a7c108804515422a6c0268bfb06ba1ed4552822501aa21ec3ac8aa7088a2bb43f18b0104f904460228aa1153601345fd89e506ba1ed42f88aa502220d743c6863d05e2001c54f411184fa04446bd827b177a1ab44a18a9f0c4a069c2ba854d050506b6026804515422a6c3da85f1154a2a74364879b0c220854107835d046a15bc32b864b0522289454f850912fa06b210aca9b009a01145508a9d0d922a942f887b50c2208ac325822c84270f5c54f41ef808a2a843da804304c9044e5528d83008a2a8451a8a9d0f361b2455380b702261f8c0f789c90d462c8c31287370eba0854135825c841f10fc14841f7808a34dc026871683b71a241af85ec83673834102804d008a190c6eb8d371b8232fc0d9885306e61f9c6b1817e836b247411741b3809a32fc16c41b19c1a0814552804d197e2a9c74082910b3e32b4617823702fd028e0228aa10296052451a8aa5158e387c4f28e9310d206c40228d37009a03dc3d88a5f1a8a2a9406c8dc1197e028c1b98e0d0c861c8c38c82ad016506c60228aa1009a1c2c3b8870e82f332fc16c41718fde02f209dc04d0a520964273815482431e340bb4111808a0484550410f99562b22073ca9f1a1a17e206fca9f1a1a00846a0858318e5034e4fe8c4d18e634dc0108d4081631274749403b953a09240758ba8805b00b41788007153d00b60168a9d1196037c0168a9d00760d7431e81b11b82009469b804d19ee32b418b8315089e0dcc61f830916ee35141c0813b024e190c72081b501ce0444087817901a6084c0f987e9000e3a4c6eb8d0b18e227f46268aa3146605c43218dc1004a34dc67b8cad062e0c541848b771a8a375c6388a9d0276084c4fe8c4d154628cc069844f06e60e0442b8aa51c1a114461783ff19b203e41ac8519154e3a042fe8bd506e2167c2ce84bf016105c61f980990b5e30bc0b88359075a0e6c2fe8e1f00ca0904717859d17aa1ebc3e08e23136e347c40781b306fe1e7c70641b5805a2a7406f803b06ba18f409d842908420a9455a81db036906ce3e4823f041e217c26b861a816335bc058413b881e04ea0bfcdd71b8201941208167978e0a2a039c80b051100ee0d88dc1004a34dc0268cf7005a32b418b8315089e0dcc61f830916ee35141c08a9d024e190c06f8e41058e027423e81250062375c5538e8118e22a94706859f0fc6364c1ae81f309f6315422b8e930852103c01d8d0b13fa01cc2708213189a2a8c1ff8cd9178e14644058bd510421f7c1184073953a092409380310e0a059c269403b953a049c12481a7030603540398563088a00ec0a884e912c900b606f835d005a18f41788007153d00b601682f1000e2a7a016c35d009a0a340b8843f154e27242cf8e8108a611544cf8445187e2a6c3c681f31d26037c3f481b11c82) (ReplayFast.packedGroup 6 0x1c046407d800e01f2108c007001106f600381bc814b001c05240bf800e02fa077c00701dd029e00380a6809f001c0278aaa8153001c054405d800e0172067c007019d044e0038112841f001c0664139800e04e2049c007012501a60038068816f001c05b420b800e087a103c00704e1080e0038aa5069e2aaa0fdc007041502ce00380b283f3001c10140ab800e02aa0fbc007047107d6003881c83e7001c17e41f1800e14e4555411f800e047c55541ed800e1da20f5c007045907a6003821883cb001c10b41df800e09e20eec00703d1076600382ae83ab001c4a28aaa83a3001c0ee41cf800e07620e6c00703a9012600380488383001c0e041cb800e074204bc007012d072600381ce838f001c0e441c5800e071a0ddc00717c10676003819c8053001c0144191800e06420c7c007031d06260038188830f001c0c341b9800e26b20c0c007030105ce00381728367001c2624103800e040a0b7c00702dd05b6003816c82d7001c0b54165800e05920b1c00702c506c60038bcc82c3001c0b0415f800e057a0d6c00717b906a600386d28297001c0a54149800e052209ec0070279069e0038b691555066e00383b48317001c35f4185800e28d20c1c3ff1549053667b8a9f1a1a160c069410d8e5a1c6c54e82490299041e31c86c30325035670f8aa51c1a1a2c1e940a3953a1c2441a81270e0901ce54e887f020d017e6a18a9a8097387c282850b00e635ac589402d81ee1b0c1844025895e10344728232802b1464552400795522a7c0128aa106ba084460180d50306001c553844508a62a942b182db05e202740168015158a0b54547805f08222a7408687e313920cf436481c5039621da00aca9f06ba060c2b18aa5034e300c00a804b00be244c0518a9c80972a7c02581a7002a190c6eb80251a6e33dc0168cbf001637041b987e718062a9c0f983430b3e3a4c7068e811c822a6c61f81d701ee2ddc6a2817781ce0242025c04100961fa20b8c24b1539035e4f281bd155200cc00480e901ad03c63da86c90f96002455480cd17f602b438f86eb01e205bc00080428073010c01c4167876a2c3a08cc119006207c20accaa90066279401c851482a300ec1e74109954206845ac8aa881fb2a6c1df8bcd0ed22a9c1148aa902121a6a036c06d01f9053e12b86c917b502167418aa7095e140c04282328277062c61a849680c71aa403141299c3e338c520410b97ba042a088c72b1b8103f607c824915e20fe207accf701cd03ae2898c350315032e70f859d0f1e388c1b640c5948202d67408bd506e201ce7498aa71d02167c03940ad8be21ed41c840a3954e20543f181848123387c6eb8b270482144c0b3407d808a34dc1b980911b8101d61978147037101065548aa5008a2a8454d8041009607e2020c04d008a2a8454d87b50082205c4098075153a1b2425481ee80eb279402088191c822a6c2f880ad016a01f42738aa5016a360c4f280411026011455088171032013454d85f100ea010440c8813008a2a8440b8c69016a2a946c184e70146032c27383610d1203144c586dc819718f43f7804110b6139c55280b51b06279440b881915360114550804d01d611145fd898b019503ae022804d15362a843da89410d6202f203ac41f0f1a18f41b0868906be0314353844300622c545fd80a3163207bc3598625118e21740a8819b0656198c667807480fb03d420f878d0c7a0d845538c2f153601342f880f504ce387c20f84c91d022a946c186431bae011469b8cbf187e03dc4298dc106e61f9c40988171c1a2a8468683c301d6351458c81ef040a0194312885d195a089c5e387330376198c5518241123e314c66c8bd501b2177c711807d06f103d65528813008a2a8440b804d15361ed442d80f502ca06244a184a881eb011469b804d197e30fc07b8817153617c440983c31a8a3a045538aa51b062a8463487b507a230bc0758b19071607bc0218625044e0c74399829d04de2a9402681cd01de06ca075c045009a2a8454d87b50daa12a2051caa5016a360c05689e50082204c40b88191c8201340228aa115361ed42f88c3f0e1204c436a894312c20bdc0c482790c4a028c39940cb8312070205ac0ad13ca010440c804d008a2a8454d87b50be20d7431e878d083e02d4273843f12821ac40b840b59c1a011469b804d197e30fc07b8041102e2a6c409835d078635141028a9f0c86375c4298dc106e61f9c7208aa1154a3a0461780b5009a011455087b50daa12a205ac38b03de01941138bc704822f540f540ad93ca010440b8819009a2a6c2f88aa5008a2a84415882d104e02b4151835d08ee03d4576801108a6107c09481590ff62a7c14e826307ae17742b28273044102b64098817009a01145508a9b0f6a17c455280ad02ca250c11640ad902e204c4158827154a01340228aa115361ed42f8819b0c4a250c116404193ca02b405a8045154206b40268a9b0f6a03ac02080cb09ce0d84344835f009a2a6c0228aa11a862a946c18a350f6a17c426886dd0d4e06f45fd898b05b6010c0308af6819718f43c686b102ed010654d8045154202d451a804d01d630bc2f887b50e1a350c13d80ad154a360c0d68c3f01ee32fc55387e301960d840778d0d0786010411381f70f3630a437686ef02d208ec4274041808a34dc0268cbf187e03dc4298d450616)))) (q (q (q (ReplayFast.packedGroup 6 0x122031ca9f019a00d404680611c3e01140168cbf19ee0d0c0048aa7154a06b47068aa900662a8454d8d371d02057c4f28bfb0d7635140268e9300d607042bd806306b60cc40d280e700e2030c6e081bd007200ea038ca9f1c3e04a452081fd01fe1dec7174063800200a4035802d197e33dc0058d3706862a9435d8d4506ee34345508a9b17f60024553815f084e383455482e91d021cac1fb81f11b822484085817916320e0410180e7195a018a035c001005200b465f8cf7001634dc1a18aa50d7635141bb8d0d15422a6c5fd89e5084e383455482e900123a041b081610e5607c401c8dc1195a05e41c080e700c72b240f9404d953e00040198d37005a32fc67b8343154a1aec6a28aa115362fec4f28009154e057c01a8061084e387c02281ad1c1a2aa43da82bd0af201340e0836102c2059439583b10086250c61f8dc100fe0dec52e80e70d162c2a01ac029153e018443d8427005a00cc5508a9b0be200245538aa5035a2aa43da8e81006a00b465f8cf706862a940198aa11a6e0b6c0578193187e2ddc1a68d4501ce031201ac03500c2387c016803315422a6c2f88cbf19ee002c1a18e0d15521ed469b80630d7635141bb80cd01ce1f3c06a83d30a26338c06180f31b82043412b8390806b02d405782bd0af22f8c08a81170dae193c0af804d13ca070438480390b960d8435b8c27006a01ac0388284819b2a945548033020e2a82062c0611c3e33dc7068033153634dc0168cbf0f9e0354289814702ba2a3419b8d990f8e04dc3154063805a32fc1a180331a6e2a74655810f0d52064c03187b9069a35143e7802d00662a8454d85f1153a1b243da893b1c3e38345528009154e03541e9813f02ba1a541d985d913d630ac23240af8052002455381ad15522a6c01680b502be01345fd818903810236004859f154d01865528033154200240f68aa680bb2a940d6803104921f8c05d404d953e0024553887b02be06b41748a9b005a1ed42828975130e263c2f88709086604c454e87e30ea21bd4274830709aa00c45f140458066011470f80011a6e33dc0168cbf187e0dec5548ac501ce343404e833105d22a940e2808b00122a9c7068aa115363a042cf804d000e0562026ca9f005233dc0168cbf06862ddc6a2834d0f9e2aa40048e81153a32b401d88c11b2e370474981f4808b00245538aa5006607b45504033954a0024553815f00022a7c0228aa905d2068401988af04be027c097880301b60824100823d00122a9c0d687e3038a109c13a8acf03c603ec2db8ac5043200c404989b1011a00b40c081390396088c1c98baf03b60134667819908ba09a40cf404d800e1122019c00115520ba404f8a9d1362084410e4017987e05c2004ca9f00022aa417480091542004c0d0809f17ea050c3b04009954a2a7c00b8a9d005a2aa4004887b0d4e02ba00bcaa51536005c08d80a6802f005c1718032802f000400b802d15522a9402e8a9b0f6a1b243e5899f041e059c0664033800200b45548aa500ba2a6c3da86c9008605bc3e582e9015a17c44f285a30dc21ba4019800701d100ce01c86111d0607140fb81ad00c20a5a00bc00115520ba40088017084e0cc431e402d95522a7c0168a9d0f122a840198aa4805b2aa40008a9f005203c41638aa5009a048c08481ed1c3e057c43d80330f1232b418b84730b0633dc18a8d0d141a34dc6a283770fc606b4093850f05d238341248c1f038a2b1463c811f03660d6c0bd89a912ea054461f81011b8200b4671838101ce0f4c0624109953e00a455280f1009a048c16381ed1c3e057c028887b00661e24656831708e6160c67b83151a1a283469b8d4506ee1f8c0d681270a1e0ba47068249029605241ef8365119631e408f8c6109a637040f2817b13522f8c27683810ec630fc08083d3005a02d407380c30251031606180c481e30d9455340c7818e2a7a060c1630c1d02e604780b4815f0004562868913d1028654e84e702622e3c23e86a680cf2a7c0438a9d0e861d32014ce4100032a7c0788aa1047a03040848a9b0be22aa40d08001028a2a9404f80b903220984014813105c2197436581ea800303c4550809f153e03c455080670322054c54e8aa9000208f40848a9b0be2068435c81af04c227942d180a1015e33d43f78a9b0be22054435406781e22a84554809f0282215454f80f11542011411e809f0322068435c80670d0a079c1f585b283232a7c06080f11542068411e82210d720984084821f153a06445538a9b0be224bc0d38aa5035a13d455381ad13ca057c30c422181e2027c550421f953e03c45508aa90342027c3114191953e03c45508aa9047a0684098809f0ab103065548aa5102a03040c8892f1535026e04d8310843b2a7c55081a110f6093a0dbc1b701690866049833083572a7401b8738828308f40d581410ab1004e00980170356093a10bcc3f119901ce00c801d00e508565f1855c83a7195c6b8814b0739074654e824909ce074a006c7b515610026006800f00221d340048a9a81e32a940e88a9b01e1084e54e86a919ee34dc087862a83a30304554419b864e1eea078c19b03a1035e0d28a5900ce22a416540cd800e035a004c00700121ed436487cb01e202641f480cc836b001c0784039800e00e20b3c00702cd036600380d9036a27ba07ec00701f9042e003810a811b) (ReplayFast.packedGroup 6 0x2a7c009887b154e092407c84e70036003469b81a10f0a1dd409789e515360f9c6a186b7091a0464096400d80322a7c00080290006003c553801b197e0d0c35d8e0d1d06343423880171c5e38c454b866511d235143b5800d025623042d58e931b822cbc0c98176801b2a7c001800f0032004c6868471154e006c65f83430d7635143b580171c6238bc474814b02921c8c3328a9709ce21ec42a89e5001a2a7c000800f000600a443d8855154e3a0c0088375079e3a4c0c98b2f13fa07e2006c6a71282003454d401b953e21ec0438743024e2154390853f02ea049200bca9f0002004c55384e710f6279400b88c1086e147c0ed805712822a1418f899100bd005e001800f0032002454f8001002627946868471197e0d0c35d8d450ed621ec5538e93002e000c003800900262a7c0148aa71c1a139c07c82491d0604c4364814f07ce009c23e8dc1040a069406b82cb0d4e190c63887bf190201645e38adb01fa202c094827e802f005c54f801310f606d454d4017802e06f41798c81034621543a6844106b631845428a9b063e1e343da8bfb1a86010c4c087ef1316275200bca9f0006003c00c800100263a4c4f28d0d08e232fc1a186bb1a8a1dac43d8aa7037a005c099868902561a9c54288550f1a318454d831f0be21ed45fd8d43008626043f7898b0486275200bca9f0026000c014800f154e32b427380f904923a0c27b83e7004e11f40d282cb15b61a9c24680590d6e03f46a181f918822332009ca9f001e2a8469c801315521e24168801680272a7c0048001001e001c00180291542068404f8253047a34e45528e0d10f6007455482d100262fd435c813117ee2a7442a8a9b187e258c130825108ae0afc31e8735048e1e3400d8001154a24845fb8a9b0be206b44e487e3005612042fa801e80373a0c00d89e50c0a1f2c70f82b70149007e4e485f113ca18141c8815f0dc60a5a00eca9f1542068456b8aa88037000c3a540198b062a7a007ccf70013000c02040079bae000e0008aa9000e000c0048ac5154a0d8400c800f013a06fc017892101522a7200cc001005200d400f8d3700662aa4562835b043a04f40048aa7154a06b41b08e0d05d2001c0f681b91c3e00e401b87e30d120834025801d00122a9c0af81ad000e006c00c80031c5e38c415b8b9d13e60fc40be401d803a0004025802d197e00d400f885315522b141e18d371a8a0ddc19883810076370200ec3d3016a290400e804501e9007654f804b195a00d469b801f005a32fc1e18d451a1a3834003801b003a294432180231b261f1c61f8c2f061d012e0008009154e2aa40198aa500721f8c562836106b6087409e81b902be2a6c01687b50d9204e40c786e50e2100e6000802d15522a94562835b043a00244f2833105c62a6c7408a9d0072046c053403580022aa4562800700122a9c04d821880670004554800700122a9c019809b04322b12019c03300122a9c552815f009900ce0148001005a32fc00f8a1d000e2a8469b8aa9004600247408aa719ee2ddc1a68d450066027461f8035195a365c41f87cf154a38340258033006a2a7455482e90a0a275c630404b9d26167c0f68e1f1a1a07cc6e0803b06622b1201ac02d15362a843da86c901822a942f8861103d500ce5528a9b15421ed401980c11536029a019c009154e057c0048aa7153a1f8c1248007006e06b401981b10316230c05d4033987e34dc00f802d197e287467b8b771a8a0d3407387cf1a1a001c706801b003a29443218023026e18ac3e38337027630bc54f8029000200247408bc71552001c54e802f195a160c67b801b003a29443218023154e00b465f80dd19b2023c5ea80b5004a2304230833102220d1200fc02d0325001e61f800100522a7c0198aa9154a007c01a804b009a0ba40048aa7154207b4562833102261a240768e93029200b40e2814b035a07040b680d915361f8c15a805d000e3614555405d9c3e011405b8cad062e34dc65f82d913f60f0c6a287cf1a1a30bc70687b51d020c3c3e3833701d62f1c05a82070252290400a85e501ca1c8c26d839104ae3702026caa1030a00245538a9b0b12127c0ef404b8012057c553404580122aa4553815f154a01145528009016e32b455381ad05d22a8469b802d197e052c0a481c505b207040b68ac901b21742022c009154206145538a9b0376162424f8188806b002400f8aa515360b6c01a804d154e02dc0e3816b03dd00d6014803315422aa4552801f001200d46e0802d197e01c4429807d143a383469b8e81008a002416d8aa5154e2a8424f8188808b1aec6a287cf018603ac5e380010052002400f8113049200c45548133013a2a9455387e300662a840d682e900ba35b402280b70382230c22b8803081e26bc3ad8061039631e43828083009501860038196809b30bc11340458012057c5534035813a0024553840b02ce082c0ea81ba803f00a40048aa7154a06b47068aa900662a8454d8d371d0200b465f8cf70686002c022806305b6057c5fd86bb031235141bb806b070201c407380c3003e03ac5e3401f805200cc5508aa9154a002455381ad008a018403182db02be00b454d8bfb031201ac69b8cbf19ee0d0c35d8d45009a3a4c01a8e1f1c1a3a040618129002a081c17a801f09b605746cc862b187e04da038c02d032501ae6e081bd02ce)) (q (ReplayFast.packedGroup 6 0x3c5548aa710f6019c00e8d370326039a016c20500ca09441208bc71c462f540428ac901c5007654f80290006003c00e802b1b822aa4011887b1d062a9c0108789197e0d0c005802d00260844552402d953a32b439c80f909ce04bc18b8e0d006230fc1f38a790d4e00446cb8d6716ee1dac5158e9301be024200eca9f15522a9c7508ea3096612d425b802d005e00740198d36803b001c014800f154a3a0c0118e1f154e00b454e8e0d1d423a8c25c89b51736190c6568317062a11ac0158dc106e61f9c1e98bc7136612dc65f880514f22ddc6a2801d159220fa019c13503562b6a017ca9f154e2a7407c824d00a22bf409381ff00f6031c16f807701920252016ca9b002e2aa200ecaa5000600a40038e0d00463a845538ea3097226d45cd802b1b82387c1288e23136e086c042401780262a9410881bd002a004c00b801c80572aa400d40239536000c0eb401f801e34dc0738cab00a5007636481cc80372a9400d8aa7037a2a6c000801300122a7c0a78bf710f60b7400a87b5030e005c54e803b111600f43a680ad09520744220806f032a010c0c68b4d0c75005e00987b50be2030430880170599006e0098aa5002a042c00d89430379006e0098aa5002a042c54d801f00262a6c5528015021606f400d81e908b5006e00980030002102c00a8aa5035a057c54d81bd003a00f427782490be2006c08589e505ba028c35986b5163209f43c683fa803f2a740f481bd1632022200ec01306c2012416d861100760cc200dc0130f6a2a6a00bc01313ca1b2435a8079012d00560028aa48023006454f800f0f620c541848b771a8a266c69b80210f1229fc515400580262a7c43d8a9b0f6a17c40088005027a279400a8a9d0492007c00b801d06c2059401f802300361ad441a81dd02ad006e00c80030026003c0038029153e00140088a9b002a057c0158a9f0002004c001801f003a00fc00b816506c200140088a9b002a2a740de89e510f6139c00d84a717f604ac0218b1902422a12015c1ad003e007401f887b153a005c1b081650046100c0f686431a1a11c46e08615062a1aec3e687e7001a01946388c3f195a0c240de89e500860b3416d8c2f00561e2469b80e7154628cc04780b50a3e0852015c013001e00040038a9f005230fc18489fd017a07843c686d10c7a2a8c28f8a330171008e0008003002627943da85f10256049c5428bfb03d6245c3c68b1904f9007e00c800f000e004c0048a9f0052000c008800503da190c68684711b82185418a86bb0f9a1f9c54d8015153a00340328c71187e32b418482491c3e057c43d87e3035a04f409886d50dae1e140c48d370372039c5518a33011e007c07c84e707ce11f417280a11c1a035c0d2848d19c602c4055401f80522a7c05a81b70a3e124a00eca9f0032004c0078007000200a40018011000a07b43218d0d08e2370430a83150d761f343f38a9b002a2a74006806518e230fc6568309049206f40af89e510f61ed42f887e3035a04f400b836102ca00740098a9f002e059454d87b50be21e1c3c485cb03d5007669b80e7154628cc047801d05c61ad41ed8a85106a0774093801b0f1a055405a841f09d225e437a401d80262c642f740178032003c54f80130012000c0148c3f000a004454d8015195a0c2430a83150d762a7400681ed1c3e279468684711b821f343da8643027a05240a580170f1232fc03a8d431b2e03bc706814d0165005e00c8003001e001c0148a9f0026001409e81b9002207b43218d0d08e2370430a83150d761f343f38a9b002a2a74006806518e230fc656830902be27943f181ad1a6e039c5518a33011e005c00c8013001e00a40038c3f000a004454d8015195a0c2469b80e70c2a0c5435d8a9d001a27940f686431a1a11c46e087cd0fce04f40a4814b003632fc6a18c2f01de07ea00bc0b5036e147c4c78493024e350a00ac013037a057c4f287b50be21f8c0d6813d0292052c3648611139208440e7805b0312010c16681b902e615bc3bf816d017e0f044b38b410de21b844ab87530c0100460008bf70026004454e8a9b0d92005404581730f6a072404e80990be200140d6813d0292057c0e98017108e02b437088d0802f063c3f1401582ce004a008ca9f0002004c01e84ef000a1f8c0d68149029627940af887b02ce02740458a9b0be21ed400a8013000a2a6c3da85f102ce022c3f18249027a0524070801b0d92004200ac015153e004c54d87b50be2022c43d813d02921b240da8010802b00ec1988a850f1a056c00a8131029e0c1c3a840158026000c05e87ef083d00460b981d3031d00366a28d37025e0daa002c00f0006001c0008013153e2a9c1268d0d001a2a746558317062a1aec0088d3700a635140738735060600540288087100e2a6c61f8dc10c860a046178013000e0064007800300522a7c74183031b822a8c0c18bc70f6a17c45538149029627940eb805b04822f5404280cb191219246298c51178a05a434083291b32034433e8b970782163400287ef0fba05fc2c58e93140e23842bc8055008e070a00ac003001e00240038013005200346558317062a1aec54e80111a6e351402980e706061cd43648e830292052c65f82131a7e066c0c18bc713ca2a6c3da8075002a001c69f888d1c19005600a8bd5010a0e140018a9b03ad00461088012801b) (ReplayFast.packedGroup 5 0x167c68684710f1234dc08e8d450ed6004400a8e81000a005c54d4005953a32b4002803d00622f8c7498639003d001655280050039007e0078003005234344fe81f8803b2a7c00c8013001a00ac55280030052003c0088445035232b454e87e30b3e07b468684710f1234dc08e8d450ed60054740801d09d213bc37a83e5042e07e200ec01900262a94006802b153e00a4003800f0006004422281a903da2a740938249195a387c68684710f1234dc08e8d450ed6005403983070b7205f46718975187e0c24073880d016a04a41238e0c8023006c54f801d153a0414093887b10aa2f440078007005600340148003153e2a940138507003a007c0af8a9d0362049c1248cad0c8637043c48d370c2a0c5423583730fce1f8c00a817b0dea26a40808c3f0022019405a8129040a3832013ca9f003a2a74082887b10aa318200fc013005600a40068a9f154a000c003800f003a2a740828127195a190c6e087891a6e185418a846b06e61f9c00a81ed02be387c0e0811d10f6351442a8c7100ca007c05a802d1352269c0808b9b148228cc0138aa2805b2a94006802b153e005400e8a9d024e057c082887b10aa1f8c5e886f4804f2b84073401f954a0034015815f0fc600542838975163e1bd200eca9b002d0056019800d153e00546708643195a383400e8a9f153a005443d8437005a147c037401d9d26007c04980870076003c0068aa50026000c0148cbf1a6e07b470f8317062a11ac686801d02f20c2c01180b2803f2a7c00a887b10aa1d34220806e802b00540098a9b00662a7427380f90492007c0138037026217340564015953600cc54e80f9005e007c0068aa50026000c2f88a9d002a27940858bfb12862c6402182cd015a09ec2f085ef15aa0a140c686068067005c54d402f954a06f2016ca9f153a23043a6401f953e000443d802d06b6021c42a863d001a2a7c552802d10f60d6c220808710aa00bc01682bb1d260e6400f402f850e121423f804f153e002454e806d15f9007e0098aa5153e003c00c800d000600a468684710f12047469b8d4506ee07b470f844110f623640338743003e190c0598e0c805b00bc54f800d154a004c390808710f61d34085802d00262a9416d8103037900b60ec802c805f0014552402d925a004c552802b001a057c08582db03b201a4166819d0d2e25cc468402b801a06b45524023801e00640698c3f1b2d007669b801d1a8900360068aa9002e2a6a00ec00f062e0c545bb400d801e001c54f8003001200a45528643003a34dc0158dc1195a0c5c18a846b06e61f9c5538a9d1c1a2aa4011887b1c3e3a0c0338cbf1a1a0474006802d153e))) (q (q (ReplayFast.packedGroup 3 0x9c0128003006600bc6568d0d185e003c0f04025804a0032014c00f01cd000e0018029019500f6067800c8077000c032400b801e002a01cc00f13f9001e0038aa2806f00a44db4035801e0d0a00cc019133500c60038c70801300243178a9e805f006464440018002115a016c029178d009e0148bd4803f001c3f3401d92422a92009caa50fc60032008c013154a07b40064005801e00640068a9f154a004c00181ed10f6167c68684710f1234dc08e8d450ed6004400a8e81037a001408182db17c63a4c00e8cad003618e400f401d954a004c0de80050206184454d4005801e006454f8003154a003400981ed10f6) (ReplayFast.packedGroup 2 0xc401d8e0d146600b466c808f1c46009c0128003006e38bc7188ce10012238c5524009801223a455240098a8600240af800c80130024006802b010100266568c2f0011003e0088005197e002c01a8c3f16ee006c6e087cd0c86007c00a8e811a8a00c401d802d001e001461f80f70051003e0038a33011e)) (q (ReplayFast.packedGroup 1 0x8c00b8cac8003003c69b809f0042004470f8005197e002c01a8c3f01ee2ddc00d8dc10f9a190c00f8013153600547408d0d007a00e40008019003a) (ReplayFast.packedGroup 0 0x5548005197e2a6c61f80f7003637046868001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4800000a000004080001000000004000000089000000020000060000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4800000a000004080001000000004000000089000000020000060000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4800000a000004080001000000004000000089000000020000060000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 30, 53, 84, 87, 91, 122, 156, 175, 182, 205, 207, 231, 234] 0x4800000a000004080001000000004000000089000000020000060000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j5.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
