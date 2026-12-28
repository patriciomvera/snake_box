import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe619c32863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x110a1f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ea394718c5)) (.fork (leaf 0x1021fc3b83f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb8d6a236)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be3746d89b)) (.fork (leaf 0xfa1b42682d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x20230440841)) (.fork (leaf 0x1822c4578ad) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da3345686d)) (.fork (leaf 0x16e2644b893) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xd7da8248)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be3646b897)) (.fork (leaf 0x1ce1bc33827) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x15222414809)) (.fork (leaf 0x15a2ac5288d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee39c71867)) (.fork (leaf 0x15a2744680d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x120810)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfa1d439835) (leaf 0x11562326a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3cc5a8b3)) (leaf 0x17a2e45a8b3))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17a2844e81d) (leaf 0x148689510))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe35bf24e)) (leaf 0x1a23346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 11 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1ca1d432863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x6604c)) (.fork (leaf 0x1d22a452889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea394628a5)) (.fork (leaf 0x19623445883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11e80c)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1f636c6585b)) (.fork (leaf 0x1e61d439853) (leaf 0x110619268))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1da3345688d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e638c59873)) (.fork (leaf 0x1b22844c889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12681c)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235c6a899)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xea1941a825)) (.fork (leaf 0x1de2c45788f) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d239c728c9)) (.fork (leaf 0x16626c49883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd0d9a244)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x2023846f8d9)) (.fork (leaf 0xfe1dc39837) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb0d5a2b2)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1c22844e821) (leaf 0x1468dc))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xe95cb252)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 0 2 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 16 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe61ac33863) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x13224444809) (leaf 0x126e46274))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xbdd742e6)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1be36c6585b)) (.fork (leaf 0x1de1bc3584f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x10ca17) (leaf 0xde1ac33863)) (.fork (leaf 0x1e22c457891) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f63d479873)) (.fork (leaf 0x13225c4a889) (leaf 0x142854))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdbdb024a)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1d21e434867) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16224446889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x121892)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfa1d432855) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ba36c668cb)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23dc798d7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe65c5388)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e2b45582b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19a2444688b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x11f80e)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1358ba))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1da394568a5)) (.fork (leaf 0x1762dc598a3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x145683504))) (.fork (.fork (leaf 0x109159) (leaf 0xe05b9370)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1b435865) (leaf 0x1328b4))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1aa25449815) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd45a1246)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ce39471863)) (.fork (leaf 0x1021e43b839) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb4d62234)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xed5d3254)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 10 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b635469893)) (.fork (leaf 0xd619431843) (leaf 0x12c828))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ca38c52865)) (.fork (leaf 0x18622c41803) (leaf 0x125643274))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xbbd702de)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ba36c6585b)) (.fork (leaf 0xde1ac3384f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822c4578a9) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13e675282))) (.fork (.fork (leaf 0xba15422815) (leaf 0xd9dac248)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1be35c63897)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x130830))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x7a0d40e815)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de39c63867)) (.fork (leaf 0x14224447889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xcad8e240)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1ea1d439835) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1ba354668c5)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14968b514))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x128820)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ea3646a895)) (.fork (leaf 0x1ca1b432825) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2102202402803004)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19626c45883) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc357f2fc)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1e61cc31833) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1762d459893) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1762744d88b) (leaf 0x144681286))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdf5b736c)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c23646b859)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x106605262))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0xda1ac1682b)) (.fork (leaf 0x1de2bc5588f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1aa2644a893) (leaf 0x140850))) (.fork (.fork (leaf 0xb615429843) (leaf 0xd259d338)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb2d5e2ba)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023e47a8e9)) (.fork (leaf 0x16629c51883) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xeb5cf252)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 9 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 0 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1e635c69893)) (.fork (leaf 0xe619c31823) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x87)) (.fork (leaf 0x1722a453889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d239462865)) (.fork (leaf 0x19226444809) (leaf 0x128649276))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xbfd782ee)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021c436851) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c456891) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1422644a889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdcdb224a)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xde1ac3182b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1622bc5388f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1a22c448889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xced96242)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21dc39867) (leaf 0x13783e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f63cc6d8d3)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1822844e891) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe7dc8250)) (leaf 0x1ba3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ce1dc33863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x14620c11803)) (.fork (leaf 0x1762bc5588b) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1de3a473867)) (.fork (leaf 0x15a2744888d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc758723e)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c23746d89d)) (.fork (leaf 0xf21d439865) (leaf 0x11462126a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee39c5b8a7)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x146685508))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12789e)) (leaf 0x3943a8670cc1963084504a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1b43582d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb215429845) (leaf 0xd5da4346)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e639c718a3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12163b272))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xb6d66234)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xeedd63aa)) (leaf 0x3a03c0700d119c32048050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 6 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 10 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 17 7 (by decide))⟩,(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b6354698c3)) (.fork (leaf 0xce19431823) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1ea39471865)) (.fork (leaf 0x12622c41803) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xb9d6c236)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1f63746d8cb)) (.fork (leaf 0xe21bc3584f) (leaf 0x133836))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xde19c27847)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xd8daa248)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ae34c63897)) (.fork (leaf 0x1ce1dc33827) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xba1340e80d)) (.fork (leaf 0x1da2b45588d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ce38c53867)) (.fork (leaf 0x15e2444788b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc9d8c240)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba36c6689d)) (.fork (leaf 0xea1cc32835) (leaf 0x13683c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ee3cc5b8b3)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17a2744a81d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe3dc037e)) (leaf 0x1da334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1ca1d436865) (leaf 0x12e82c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x6a054)) (.fork (leaf 0x1d22c454889) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea39452865)) (.fork (leaf 0x19623c45883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc2d7e23c)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1e61dc39853) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1762744d893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdedb624c)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xee19c1b827)) (.fork (leaf 0x15e2ac5388f) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d239c72869)) (.fork (leaf 0x13a2644a893) (leaf 0x13866927e))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xd1d9c244)) (leaf 0x37c3f8600bf1742d84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x2023846c8a1)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb1d5c2b6)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1171a1) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xea5cd252)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 9 5 (by decide))⟩,(low h 95 [96, 93, 91, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(bitC h 15 1 5 (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 16 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b635c69853)) (.fork (leaf 0xd619c31823) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x85)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1ea3a472865)) (.fork (leaf 0x19224444809) (leaf 0x13b846))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x11d88a)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f637c6d85b)) (.fork (leaf 0x108a0f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2023c440871)) (.fork (leaf 0x1822c4568a9) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f63dc79873)) (.fork (leaf 0x1722644b889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdc5b124a)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xda1ac3182b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16228448889) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xcdd94242)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fa3746689d)) (.fork (leaf 0xfa1d42a835) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ba36c6a8d3)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1c22844e899) (leaf 0x14c691520))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xe6dc638a)) (leaf 0x1a23344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 15 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ce1dc34867) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x11620c05803)) (.fork (leaf 0x1762b45588b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19a2744688b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xc658523e)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x17e2dc578a7)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xe0dba372)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c23646a899)) (.fork (leaf 0xda1ac3282d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1aa2744c895) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd55a3246)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021e434839) (leaf 0x139842))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1fe3ec798db)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xee5d5254)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 10 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e635469893)) (.fork (leaf 0xe619431843) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023fc7d8df)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1da3a4728c5)) (.fork (leaf 0x18624c41803) (leaf 0x125e44274))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xbcd722e2)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x20238440861)) (.fork (leaf 0x1622bc54831) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x10d197) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x12589a)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1d21a433865) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x13a2540e815)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ce31c53867)) (.fork (leaf 0x1a224447889) (leaf 0x13466127c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xcbd9031e)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba3546689d)) (.fork (leaf 0xf21d432835) (leaf 0x11762744c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3946a8c5)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3545a875)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xe5dc4250)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ea3544a855)) (.fork (leaf 0x1ca1d432825) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2402803004003004)) (.fork (leaf 0x1762bc568ab) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12d653278))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xc4581300)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xdfdb836e)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b235c64859)) (.fork (leaf 0xe21b43584d) (leaf 0x107607262))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xde1ac1782b)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d239454869)) (.fork (leaf 0x1aa2744a893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xb615429813) (leaf 0x123816)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ce394718c3)) (.fork (leaf 0x10c177) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11a804)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c62cc51883) (leaf 0x1478de))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x12a8a4)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e636c698c3)) (.fork (leaf 0xe61ac31823) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x4f01e)) (.fork (leaf 0x1622a452889) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ea3b472865)) (.fork (leaf 0x11e23445883) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc0d7a2f2)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1b634c4d85b)) (.fork (leaf 0xee1d439863) (leaf 0x1348b8))) (.fork (.fork (leaf 0xa611421803) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622b448831) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1f63cc69873)) (.fork (leaf 0x1b22644a889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdd5b324a)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x7a0d416825)) (.fork (leaf 0x1de2fc588af) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x12e25449883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x122814)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1be36c6b85f)) (.fork (leaf 0xf21dc33837) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc728e3)) (leaf 0x1722dc59837))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14227448821) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x129822)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1ce19c31827) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x12222408809)) (.fork (leaf 0x15e2ac4582b) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d239c53867)) (.fork (leaf 0x19a2b44888d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc7d8830e)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21d439835) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x17a2ec568ab)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17a2744d81d) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xe2dbe24e)) (leaf 0x1a2334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1da1b43584d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1722dc1c837)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1da3945686d)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb215429815) (leaf 0x124818)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1021f42e83d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xb7d68236)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x10ea1b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12b8a6)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [87, 69, 21] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 14 4 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ae35469893)) (.fork (leaf 0xce19431843) (leaf 0xf15db256))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1161fb)) (.fork (leaf 0x1ca2b452825) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea394718a5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13a844))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xb956b236)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1be3746d85b)) (.fork (leaf 0xe21bc35867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xba15426845)) (.fork (leaf 0x1622bc56891) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ae2644b893) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd85a9248)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b235c63897)) (.fork (leaf 0x1ce1dc33847) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x19222424809)) (.fork (leaf 0x1da2f4568ab) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ce38c63867)) (.fork (leaf 0x19a2b44680d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x120890)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xea1cc32855) (leaf 0x115623444))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17e2ec5b8b3)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1f23d4728d5)) (.fork (leaf 0x13a2544681d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xe3dc024e)) (leaf 0x1ba334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba3646a895)) (.fork (leaf 0x1ca19431825) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x6704e)) (.fork (leaf 0x1722c454889) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea39462865)) (.fork (leaf 0x13623c45883) (leaf 0x13c848))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11e88c)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1e61dc39863) (leaf 0x110619430))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x17a2d44e895)) (.fork (leaf 0x16e2d459893) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b22e44c889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12689c)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b235c6a859)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x105603262))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1de2c45782f) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239c728a9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd159b244)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x2023846e8d9)) (.fork (leaf 0xee1cc33837) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb155b2b4)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ee39c6b877)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x10815d) (leaf 0xe9dcc252)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 16 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b635c69893)) (.fork (leaf 0xd619c31843) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x15224444809) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x11d80a)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1f637c6d89b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xee1cc33863)) (.fork (leaf 0x1622bc48831) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1422644b889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdbdb035e)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xde1b43582b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x4207c0e81b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1a224446889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe214427849) (leaf 0xcd593242)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfa1d432835) (leaf 0x118629450))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1b235c6a8d3)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822844e899) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe6dc6250)) (leaf 0x1da3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xd219c31847) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762b4558a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15a2744688b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11f88e)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1762dc59893) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe0dba24c)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1b235c4c859)) (.fork (leaf 0xda1ac3284d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x720dc1a833)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16a2744c895) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xd4da2246)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021e43a839) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xb5563234)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xeddd4254)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 13 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 10 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e6354698c3)) (.fork (leaf 0xd619431823) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x14624c41803) (leaf 0x125643484))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xbc5712e0)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f63746d85b)) (.fork (leaf 0xde1ac3382f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023c4688b1)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x12581a)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1ee37c6b897)) (.fork (leaf 0xd219c32829) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xba1540e815)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee39c53867)) (.fork (leaf 0x16224447889) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xcb58f240)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf21d432855) (leaf 0x11762726c))) (.fork (.fork (leaf 0x107147) (leaf 0x1da394668c5)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1288a0)) (leaf 0x1da3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ea35462895)) (.fork (leaf 0x1ca1d432845) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x610a212422843084)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1962ac45883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xc3d802fe)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1e61cc29833) (leaf 0x11161b434))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b62744d88b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xdfdb824c)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f23646b8c9)) (.fork (leaf 0xe21b435865) (leaf 0x106e06262))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1de2bc5582f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d239464869)) (.fork (leaf 0x16a2744a893) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd2d9e33a)) (leaf 0x2023045f8bd)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e639c728e3)) (.fork (leaf 0x106a0b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb355f2bc)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1662ac51883) (leaf 0x14785e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12a824)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 9 7 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e635c69853)) (.fork (leaf 0xe61ac31843) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x4e01c)) (.fork (leaf 0x1d22a453889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d239452865)) (.fork (leaf 0x1922a444809) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xc05792f0)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1f636c6985b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x134838))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c456891) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f63cc71873)) (.fork (leaf 0x1722644a889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdcdb2362)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xd618c2582b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1422741081d)) (.fork (leaf 0x1622bc5382f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x340580a012223846010) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe214427811) (leaf 0xcf597242)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf21dc39837) (leaf 0x1378be))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1d239c728e3)) (leaf 0x17e2e45b8b3))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c22844e891) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe7dc838e)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 15 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ce19c31847) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x18620c21803)) (.fork (leaf 0x1762bc5582b) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x19a2744888d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc758730c)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21d439855) (leaf 0x114621440))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1622bc568ab)) (leaf 0x1e62dc59833))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17a2744d895) (leaf 0x144858))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe25bd24e)) (leaf 0x1151cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b23544c859)) (.fork (leaf 0xda1ac2682d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3946686d)) (.fork (leaf 0x1aa2744a815) (leaf 0x13be70280))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xd65a5348)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1021f43a86d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x11b806)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x10218428821) (leaf 0x12b826)) (leaf 0x1181d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 14 3 (by decide))⟩,(bitC h 36 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 10 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 18 0 (by decide))⟩,(bitC h 39 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe61ac32863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023f47a8dd)) (.fork (leaf 0x16e2bc548a7) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1ca38c628a5)) (.fork (leaf 0x14622c41803) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xba56d236)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba36c6589b)) (.fork (leaf 0xfe1bc35867) (leaf 0x1338b6))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622bc56831) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xd95ab248)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1ce19c23827) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1622b44682d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3bc73867)) (.fork (leaf 0x12223c46889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xca58d240)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba36c6685d)) (.fork (leaf 0xea1cc2a835) (leaf 0x1368bc))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1f63cc5d8b3)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14968b288))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xe45c124e)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b235462895)) (.fork (leaf 0x1ca1b432845) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x79072)) (.fork (leaf 0x1d22e454889) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ca31452865)) (.fork (leaf 0x15626c45883) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc357f23c)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61cc31853) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762d4598a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b62744d893) (leaf 0x143856))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdf5b724c)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c23646b899)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1de2fc578ab) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16a2644a893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x10c151) (leaf 0xd1d9c336)) (leaf 0x1101bf)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x202384688a1)) (.fork (leaf 0xfe1dc33837) (leaf 0x138840))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb255d2b8)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16629451883) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xeadce252)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(prev h 9 5 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 16 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e635c698c3)) (.fork (leaf 0xe619c31843) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x7)) (.fork (leaf 0x1622a453889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1d2394628a5)) (.fork (leaf 0x15226444809) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xbf57723a)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021c437851) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023e440879)) (.fork (leaf 0x1622b454831) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b22644b889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdc5b1360)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xda1ac2582b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e2c4578a7) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a228448889) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc214427811) (leaf 0xce595242)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba3344e85d)) (.fork (leaf 0xea1942a835) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1be36c6b8d3)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422744c821) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe75c738c)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ce1bc33863) (leaf 0x12f82e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x12620c09803)) (.fork (leaf 0x1762bc558a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x19a2b44688b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xc6d8623e)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1de39c578a7)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1422744d895) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x12781e)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235464859)) (.fork (leaf 0xfa1b43584d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xea1cc1a833)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xd5da4246)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021e42c839) (leaf 0x1398c2))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb6565234)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x148860))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xee5d53a8)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 10 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b635c698c3)) (.fork (leaf 0xe619431823) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da3a472865)) (.fork (leaf 0x18628c41803) (leaf 0x126645274))) (.fork (.fork (leaf 0xda17426845) (leaf 0xbd5732e4)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1be36c6589b)) (.fork (leaf 0xde1ac2782f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xda1ac32863)) (.fork (leaf 0x1822c457891) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee3d479873)) (.fork (leaf 0x110197) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xdb5af24a)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1d21c434867) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xea1541a815)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x14224446889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x121812)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ba3546685d)) (.fork (leaf 0xf21d42a835) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee39c6b8c7)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14585a))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xe65c5250)) (leaf 0x1a23346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ca19422825) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x640a813024043084)) (.fork (leaf 0x15e2b45588b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15a2444688b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xde14427847) (leaf 0xc4d82302)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1e62d459893) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62744d81b) (leaf 0x145683286))) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0xe05b924c)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f23646b899)) (.fork (leaf 0xe21b43582d) (leaf 0x10760740c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe615429843) (leaf 0x123896)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021e43b875) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb4561234)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3ec798db)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xecdd2254)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 17 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e636c69893)) (.fork (leaf 0x1c61cc35863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x5b036)) (.fork (leaf 0x1722a452889) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da39462865)) (.fork (leaf 0x13623445883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc157b2f4)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1f636c6589b)) (.fork (leaf 0x1e61d439863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f63cc59873)) (.fork (leaf 0x1722844c889) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xdd5b3364)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x131832))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x15a29416825)) (.fork (leaf 0x17e2c45782f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16625449883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x122894)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x116a2b)) (.fork (leaf 0xfe1dc39867) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3cc738e3)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1822844e821) (leaf 0x14685c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1298a2)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ce1dc37867) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1322240c809)) (.fork (leaf 0x17a2b4558a5) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de39c71867)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc8589310)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfa1d439865) (leaf 0x114e22442))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1722dc5a8b3)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17a2844e895) (leaf 0x148689288))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe2dbe37a)) (leaf 0x1a23346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f637c6e8db)) (.fork (leaf 0xfa1b43284d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1622bc568a9) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x10e195) (leaf 0x141852))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x124898)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1da394718c5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xda14426845) (leaf 0xb8569236)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x10f1fb)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xf05d9256)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 14 4 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 18 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe3e50d808b04ca03ea1c6c8f711f209821c2c1d7032a093a1c1c9d7144d0e062e68a1a86ff104427184ac86f7236446d8a3286f313944f38a1e869b21741a64363917a22d4519436186e60dd4123434f93a61e644b48950866b0cd441a834d90c209ba1a5c60f11f217ba1a4c67d156e19da020ca1f144e12b4020820c868f03fc1a2c125024e09a219bc9cd138212ca19aca251062085c41a433386da0da4123433186e20dbc123432f8922119a195c7fd11590ca67518eb285af0b5c680432785ae33fa192c2d719f90c8e16b8cfa86430b5c67c412f825e305218fc12f18250c760978c10863704bc6074319825e3032151c2a3180d0c5e1518c04862b0a8c601431385463002188c2a317fd0a961528be8861f0a945f3430d854a2f92185c2a517c50c261528be0860f002c5ec4305859e2e1a181c2cf17090c061678b8285ff0b3c5c042fd85622d9215cc2b916a90bee15c8b5285770aec5a342d185762d12153cb3705a20a9c59442f985a22c92164ca170591027650b809c8093284c02442e793ae268a172c49105c7182433d42e18cfe17ec32842df8f1e258449742dd8f1e25843d942db823a287216ccd150f3a345a16bccf5000233da16ac7ef0fe628ca15eca1f0516184c37542b7810201da15ac651153a193a157cb5d16be023e2bd808f14490a965ee828f17bd0a8e5fd861517f90a865f58a5f17d90a7e60b8631183104be60482951815043e5e58bc91742296c5d1400b80162ee45e3400b85aa043c1678b89059a2dec15e8b6b05722d6c09782a105460a94157829f00163ac47578aea8017002c57c429f853e2c1a157c2b516210a961578b1e85470a9459742a185422cfa097c2b71699043e16782cd05620ae415d8b9d173e2e2c5c68b8716ee2de45b68b6716aa2d1c08782a705462c9c5948b23162e04bc58a410f966e2cc40878a1c85ab0b3c16682b117662ed45d08ba305a62e645c38b7916ca2d745268b5e85a72e8c5d08b8b14ae2e32168c2d1162609ec58a42d185462c5a167cb7d05262dfa166c2b1057a2da2158c2cd059e0ac415382a316722cec5998b2716522c8c58b811516290b3e15d8b48859b0ae45ab42bd857a0aec15b8b4a857b0ae45ac42bb9682000c5a142b9969e09fc5a842b785420ac459e42a1854a0a8459642a5855e0a9458e42af856a0abc58742b5856a0adc7578ead15d10ade0058af6856b0a7c58242b185420a9c59542a1854a0a8458d42a5855e0a9458642af855e0ac47568eab15cd0ac60058af4855f0a7c58142a785420a8c58c42a1854a0a8458542a5854a0a9c7558ea915c90a9e0058af2854b0a7c58042a385422c2415182a51d4e3a9457042a580162bba151c29f15f90a8615082a31d523a9c57142a380162bc2150caff053f285c57d400b94262bb2004c0091536002a14ec0091532002a14dc009152e002a14cc009152a002a14bc009151a002a003c0091502002a002c0051486001a14ac0051482001a149c005147e001a001c005147a001a000c0011476000a147c0011472000a13fc001146e000a13dc001146a000a137ca19142a28ba134ca17142628b2130ca15143228aa123ca13142e28a2122ca0b00150906503800a84772814005423793d6002a119c9e9001508c64c5800a845f2624005422d91ce002a115c8e3001508a63d88006844f1ebc00342258f5a001a111c7ab000d085e3d48006842b1e9c00342138f4a001a107c7a3000d08263d0800684071e7c00341ff8efe000a0fec77d000507de3bd800283cf1de400141e58eea000a0f1c771001507863b6800a83bf189c00341dd8c4a001a0edc623000d073631080068367187c00341b18c3a001a0d5c61b000d06a630c8006833317ac001418f8bce000a0c5c5a3000d05e62d0800682ef167c00341758b3a001a0b9c59b000d05c62cc800682df165c003416d8b2a001a0b5c591000d058e2b0800282c3157c001415f8aba000a0aec559000d056e2ab800682b3155400341578aa6001a0aac54f000d05262a68006828b152c00341438a92001a0a0c547000d04fe2948002827b149c001413b8a4a000a099c523000504be28f8002822b14740014113800e146c0024111800e14640024105800e145c00240f3800e145400240f1800e144c00240e9800e144400240e58006143c00040e38006143400040e18006142c00040c58006142400040b98006141c00040b78006141400040b58a020022059c4f1001102c624c8008815f0fec00440ad85ae0012055c2d5000902a61698004814f0b4400240a3859e0012050c2cd0009027e153800081270a94000409185460002044c2a10001021e14f800080fb0a5c0044075852a0022039c293001101c60bc800480df05dc002406d82ea0012035c173000901a60b8800480cf05bc002406582da001202ac0b90009014605b8004809f02d4002404d81660012025c0b10009011e0578004808b02ac0024043814e0012020c073000100f60368004807701ac002403580d20012016c065000900ae0168000805300ac000402780520002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2e54183810f17550c0e183810f06062ebc5e2800b17b5151e14f8c22854330d46198547054230922a3c2b917ea0c5c18f830f853e308215cc30f0a8e0c045e282b906062ec22a3cbd706022ee45e0430185722eb45d582d305770a9c5c842b9854e0bf45cb42a78602151c2a482b9057615041534549855e2d8a2a3c51d16e5150650e8b3100c62cca003cce7000e33a2297cd23000a3492295cd3105e634ca294cded11ba37aa293ce4712fa3922292ce73099239c2291ce93053a3a52182ce9b00123a72181c2fd17360c1428e82cd16ed0bf61818523055e0bf2291c51d16e90abe5ae82af143602345af4521943e184c3ae86f08a3f326c11f8c9c83cb289c21581e5134514765b6809b16dd146e5e48bcb0bba175c13743d9943e184c3ae83d88a33020c03b451794421edc46285350fb9145614982688863102415984308a2728844628a210a7e1ed43ee4511944e201c282450f8a72194a286c6090cf1113e716844f1c5d142e0ae826e8a1324bc5668930896312c4513450780ba0ce2264c9bf0992289a282c9bb11d626b2280c5cf143513f652781f089f7086c0a781f289f306ec03b40cb818e032c12344f7883a106c12344f594460cfc1a18a47143913ce3f687f704dd13c651287931176201c4dd84ec85e70bcc51144ef944a20d4566883689db20c451242118986101c25b420d841a084403384eb843a09a2253ce2d12ca38ba1fdc8af155a22c21f0c1ed149207c21ebc4651512117a19ec28702fa094a031c06314450b1e2b685c883cf1a6c34c8a3283cb207c1eb41b38d661ac40c7c7b504c1048e40e812282f328840f381238f6a22a204ec5a7103e22a2014c7050e0228ca013c87310da09ba012c035004a009c04e80290061048619e8a22806f313c63240339936088464e403182422872014c09d006628840188a1b006a00dc0018029004a009c13d81b3144e25e41fd83f70bfa129c5108a2714360fec4628a1d0246287c3b18a2112f20fdc0bc818f1442288c1f887b50fba1e6c4f082c682f3287c5108979143617242e381790b4e17dc130418f831e287c30989e10dd2057c1f041799442079c51183f10f6a1f743c181e5058e09bc554817889d3104426ec48908b910be41c8a2487c317dc13043c9930e13320c7c161031e09820fec40707c1079e51081e703fa1f721dec85715522152163c78303ce09bc2c2884c83670b1c26e8a1f013a00cc5108031143600d401b8029004a009c13d8a1d02461d8c0d9858712f20ef413088c50f6a1e243ee43bd8cfe18ac2f8864e8367287c4ed86070dd21bac1e486bb036609443ab897907ed0b1e5108979006a009404e8027143a048c26e8a1f144200c450d8037000609ec4ed8a2307e2231440883bd058e16141378203085e215a236c56507bd10be10b846c858f204451189db007600ac012884d058e11ca1deca1f13b6184c1de89db0b0a161c137838d0f3211f44a943bd877a214c21782bc89cb17dc2f744dd804e009401a809d094d133622e8a8f08c111de244847685cb123c17244cb9cb60a6472e44c194f2094225fc5f704c1129e50e828302450fce0b783f288ab048c50e409d813a009c012803508aa04721fdc74507f5128e137878d1071047650e8a51023912764d38ac71359027604d84550076007400c802b004a0044006809c8137026c50e449b9b1a368a243cdf7052e37e2052ce7d090d0276052809c892b2a2c25942cb8de6287a164c407095d029616480a5092a0b2a24cca23091e0cf224bc20308fa255221ec43d1d0d121e21e8e848907257c4ae8a32876718ac30783b2890327d4508447f8802116223eca210446089c3ed447b84a629d412742039442080c10487da88ef0ffc22e41b18c9a06c432543f582ea0fd413744739446122419f4435886a287a22dc5fd04dd11560198031006e00a40138003143a026c08b845508b6289c5108a1b118a11cc0e2824e88e728844bc8a1b0e8a18b41fb864d0362288c1f885ad0b9605c413783f5144e1e641d0884f102a1ff41bc89e1144a287c26381bd09610fd651083f508db08943ed44698d4e17ba231c4c70961116e22a8a27143a045c01880370052009c51083c7038a093a22cca2709c60f82219c9e1086511560148031004e286c50e811714460fac1f88a21118a204422a824f14ea094a22ac5ad13f222b21fac17507e9113633f85f10ca5112e340867a88831a043428a32887f38b42268e2e887b3a0414d8e828877184c4a744398d7e1af41304437871a268a21ac9d90867184c374442f831609ba215c6b90d6e0982210c5a70b91107e0e8824e882f287c3798ac50dd50fee3ab81c504a10fe63398abb0ce90b261a083d50f3a0b221fbc64b157619221e4c3c9143d05e60bc885487c3289c0de83e087eb085c13743f3845209ba1e3ca1b0e8a0f1a1f6c793137624aa19ac33514490f8e3c487dc87c3131425943df903e1ae42d3856287b3287c35a89d90dd10f5e40e826087ab288c1a08a8506790d061a08a2287a71ad4513409b8136162450f43cf850e09621e4c6b507690f1e50d88c50b5a17221e0c53d0d06194a1dec84d041e214a1daca1f13b61ba21d9c28f0d5a17d42f743b1938226921d7c265038a09521d2c1b704b10e8642a8acf10a50e7e4eb880110990d2e315834a873b289c4d58ad9134d) (ReplayFast.packedGroup 6 0xcc415b41b586120a7c615407784fe031c04081cf00ed06be34681af036911a631b88ef051e183c2fc846888db09fc2c0846c853b1d4c14e88cb12fe2724504429191be1eea029c29100a50a9e153862485a30a9c5de82d10a4e2f42184c2a70612148c5df44cb899614922a0c5410a49188626586208d37150431046999c5238e234bce2b1c6d1a3e7148e368ceb383470e466f9c1a386a336cddb064d19ae6db8dcc8cd336e46e546679b6e372a332cd8d1b4919666b28d7a8c8f359c6be4645863a354216bccc105ad190e66182d68c833264656463f992e32b231ecc99195d18a66368c808017002c62e46278016316a312cbbd06110a9e31282a7172518965c78ba8860b3a2c182431f9d120c1218bce8b1d1d0c3e7448e8e85730ae462242f98572310a005c2b90016311a15dc2f918590ae6312830f063e0c5c15d82b917ed189617c8c308c470be461743059d1a0c1221ece7f0879149673785248c4339b429245739cd615ca30fce690ae5132e72284ca8a83390c26545299c7e150228ece3d0a390c9e6f48326864b379c19244879bca121c2948df0890f121c6fe461d9b52186e6ca86199b06185e6b6854d9aae14be16c8d42863b344418e431b9a1e0c6a18acd0d062914ae684831285b3001c295852f1a0e0b6468c452f8a5e349a295c52b1a690b5e66a82d68617334418542ff999e0bfa190cccb05f5001e2f88321000e33242a68cdc800f001c67545f1996617be64f85ed991217ae63985e998c615a6626831998720c4614f8c2686132f3c168429f8a4e0a7c18c831117de2f34184429f853e306a293cbbb0a472e3c5d242af96460aba194cb21055d0c1619483050a463a62182c3051d410ca619485270a463a5a293c3051d3d132e2658e590a4e393a265c4cb1cc515062a08e570a4e39322a0c4cb1cc1147628e8e550a4e392a28ec4cb1cbd0c9e19385291be90c9e2438e00864b0c942948df2864b121c6ff4323864614a46f74323890e37ea18ec31d06460b6469043238a5e34ba18ec52b1a790c6e18d831d05b2347a18ec52f1a590c6e2958d3a862b0c5418d82d91a390c6e2978d2a862b14ac69c431386260c5416c8d1a862b14bc69443138a5634da16bc2d7062615346724313800e33ca185c32706161534671430b800e33c217fc32505fe153467042ff800e33ba17dc32305f6153466f42fb800e33b217cc2f9063a0aec5f9831485f30a7c60f42d185a20c6c189830b17e10b4614f8c1c855f0bfc28e82af05f60b4417c85408ac739442488e5287e328741f88a22841b083450f44f984fe026427c4303830e0c0a287c27f0ad2158a286c67f0a19141613f807f00ed13f6341850e89f709fc05e809900ed139610d814f09fa13ea240c28f09c90f7e2828a26858f286c2d282c686ff09fc1ef40098012120215ec28305790b7600282dc86970a3c1a5430d86fe289a111c2231442089c186847c8bcf09445358254823b047401843b391f20eca05dc293017512ce2598a26895b12b451344b5896a289a2f2c6f1143d178e3768a1e8bc31bbc50f45df8dd6287a1c9c3931449176e000878085330a644c6429b853627b22ecc0050f6513fe14e84fe81f703ec50d45c98b92286a2e5c5cb1435175641b8a248ba720cc51242a980020aa22e8c8351449156e001855a852f0a5c47445cf8fca28822e6c7e31441051e147814687230e445124395872a28921cbc39714490e6e1cd8a2487fb0a5c1fe4399873228922e3c2950c5116ee13f807681eb03d450d40ff81fe286a07bc0f7143503e607c8a1a81fb03f450d402f84f600ba0bdc29502f516e614785ee86770cec51145b78fb628822dac7dd144116a614e8a088b471f8451043438686288a2d0c3391445167e4d38a268b3b0024508459b9346289a2ccc9ad144d165e4d48a268b2b2694513411b8236287208cc119143912be2578a268b2709fc2b145038012140a2a1c68512e6193a186cad10fc10c062a18a2085770c341808bd3021e2f5450e8bb9177a2e9c15d8b8b01ba2e32180cbb9060116460db858f8506096a013cdbb004e36f22c6c2eb05e2091a1cfc2c5073d162e06c80d5048d16264538ad1115915fe62486871895102e20582468afb0024281411f823e2872171c67f05c515ee43a8879146515062a08b3486030c045e045258a4a39da2b9c5251ce90abe1578b608a3b14745b845718fbe288228cc0df038614622b0c1ef14c207ca2afc7931071146613f836d0a31157664d86ff193915666dd88631b79155e64d87031939155604c8a1c8aa7231409188a90f6e09822a8c9790fc9153e17982ed115106d634981b504de0014134454d99b60a2c66c454b995232ac64d8c9d191e29f464345498dd2287a2a3ca1b01ee294c07a44918922288a296c0db04b50e9e42f885b14650cfe0c3826304ad0c1e29b87dc85170a2c50e430384d6094217ec1d903ae091a169c6130ce50b3e0c38250859b180c1f042b1944205540ad87da854b0e9c4318a2485470cfc51142a184f614b2097ca1f0c161be437641039012201413040e79ad20d7c6b5400b8542151c09782a305722fe4152830305fa002c15882cd059e2f645ed82d302062e345c58bcb17922d745af80e70b6e286a081cb6516f20c1c5c58bc916da040c50e4307970e2dd45c28b9b175e2ee45e142fd85fa))) (q (ReplayFast.packedGroup 6 0x289c26384b3096a072419846c786621b1a04cc4c501311e9e26383928ee71aec36c45d3944a207c2e945638ac61dca2a0c5630a8119b63d3866c864720cc3d383228a3b158c28e44878f4e121a311c3290c450c863d48320862b1ea418a431986520abc18c8cba86371ea418d46458f52191217cc32905f10aee19482ba836b0abc19481b485730ca415c42d9855e1ea419482d91b5515a619482af0ad10c4619482af0621001e15783290f52001c6c24525855e0ca4292452386520abc29148d5855e0ca418c8cb4856f0ca415782b6853f0ca4157829e821f0ca4157810e86130ca41578309192118a600586288c330ca43d482af0c311a6e2b1869a8997158c26546218ac61882294c5630a5119d641986748cdf20cc33743258f4e0c92193c7a71bba0c9a469c8331c11233e4198e0a919323542d4416982d2051a45ac195032e091a27ec033195107de27e85390d0622d209dc6b10d661d7430981f704c21bbc09d82d28ba3174c56485d0918f27643f2c9bb0fc9230605582689173194c45acab10c99229e64d823d1939227651386b513b6166a449c9db111f161442845e784ca179a443ca1f13b2184c2f248858c0618040f9488191d61b54498487d83220a0412b48319c5a20c4717487b8506030412a4879855e0ca414f857f006d21de45f85ab115121d622f8a9108c1219e045808d09d9218e3db8859917622a207cca1b01f2292407e421d810a08740f942d189ae0b4242acd551af2214e6ae88439a7e352241ccd751a7e17b241bc4c5038a0f823a4c5df157e1522313c7450116286a005c3290c4e20dc61b88350e92002a41bc2f9001520d60d68c249067380c4788e0486532fac3018bec855f0abc18083288f531ea451047a79bc2377c3fc87a714411fe63fc8a1a8e930aec15c41858e92289202bc0c1030a20a2012c057004a00ba418c96d12d609ba19ec0c1067920be5e5812d17911fb63f68956905b0f141dc482980ba2082412c2250412215a410c039005d207e552842e9037089410a85d2902f0644143847a901725e430083f6900b0acc3fd47ff8ae208542da47fb85860aa23fcc8d714411fb6109894e8fd709ac0c3825288eb061c23a845e8fcf19fc303867c8fcb23ac2cf47a18f42173a3f1c35504d1026627184b680ef026403b42e18cfe17ec1708aa10ca51f862358a308efb0a043be47df8cfe09ba21fce331c6a10fc70f8e2085a3022c3e542a799361c1c64e410f854e043c16847dd860214fc07b47db9a92357201ac0fb006a03da0d6cc49035a312a3d2c7a5143d1f66304895703ba19ea3ebce131c411f56385826e8fa70c3c18f46fd85a6184c37e469398921a4c62547d198e231e23e7ca1f0c0e19ec0ed82ca8f9b287c30385e503b619ea3e5c15303d51f2626284b68f83326c3858c9c8f77062c0b985d0835317840d485488f6710bc0ba84ec8f630bbc17482468f5f09f412947ad8382070c123476b944214f44c0876a8f57364c6cd47a99a061e5468247a79bbe0f746f047a58b0a214c0c585e08f47215c0b7884c8dfb051433d46f78dee1bf23d0caa10b991e7e2dc82608dfb1bf451947979b66371a3c2c15d029219f203cc0790b751e0e2c382608f030bb438b477f850e1df60c8824e8ef7122423342c5858a0aa220fc283083d1de6557864c8eef38947194775854a09a23b9c69b0a5210f430f830f014a0c7a19ec26b06791dc637d826e8edf18ac31782608edb31e4647476b8ae22b242d147698ade164a245c48b0e311d9e2bb883a82b7286c510853b0ae21c440ad8aa30a01073649581cd12651d961278a6704a914c629882a08ec7287c30386f90bc91d4e0ef81ab0bc91d363c981578b6a055c2e744a3944a0cd41a6857709451d261a6826f0f1a175239ec1870e5b11d41eb4727944e0714392c4c7095d1c8e5128793139613b238eca210a7e25e42da471b9436233429f8a1b0af21d442e447198322117238bc191091e1172389c7450dfd1c460ad81570b95032606480cd048d1c3e30585e48e0b1cfc37fc62d0e711bce4dd8a27099206f425846f18a6a0a82377c6390c6e098231dc63b08bd1bb60c182468dd718d431982608dd314dc15046e782ce051a372ca250ade272c36f46e18c66120236fca250f261a7236ec8b71186120a36dc8ed11de098236cc7890bb51b564b0896304dd023e0478a1a8d93117c53684668817102420546c7944e131c0e584b08d8b130c25b43dd87ba233c51242f785ea0bdc12346c3953e286c18081ff117603dc0458a248d7723cc47a826083ff231c51041f783ee07fc4a7469d944a22ec276468d8fda2882312ca1b01fe292c07c461d9c22388a191ce071bc60c8a30dcdbf1ba1186616c8db08c2f365c6d845f19b2e36aa2f7cd6f1b0917b66a28d588a5735146af4321864214aa2f5cca1196917a66508cba8ad30c24645454d98ea322a297cc7519210ade15b8c64836b06d4620452798523102292c1b518750c4e6148c3a85f70bec30e8dc085f70b6430d8dac85b30b6430c8d9885b3001c30b8d86800f001c2a68d70800f001c2978d5a800f0b6417d8313000e342a16cc2d91a8d0bee29182fb0be23332291c3190bde32da18cc3110bda328a188c3090bd63232184c3090bd231da184c2b70ad2319a15bc29f0632314214fc1b5062230f20e7c27f0026) (q (ReplayFast.packedGroup 6 0xd3453b858507412b460608a1c959307c40f68277011a17224c0c9f90872237219ac98106690b4e1d78ac505160b4c50f4a79944a217453c40e18172038431585f70c1a2ac210fc093013e087a49cc9f91271087e38b8a228433087c10c8a30958b03045624a4794460d0c52382a2958b0a0c1d746ad8d5a1abc1304abf9ad213cc6b54abb8bf61be433f85c6956f0a2c3ae83ae956718442dc40ed943a0fac02e802f01da0b6a467ccc704ee331215cc8cf057229c461f42b98572315a538cc49189629c461b4ab18d761e7a557c6010f262aae4948adb12552a962ba83349547098c06d81870b2105660ac826e953b13244dd83968333124422e407d83d601f40f6416382c606641304a9b86aa288a54cc1b9082a05a2539ca7303d11b0e51085a30d86173a54bc4910912255a4b3c3c512cd0e661dc83cb077e28c2053ca2711d62942050c0a1014e0e6254ac7b70a612a4651383310e491dee208877a905306244144a8d931e073a0fec1fd144d2a2e511806107d61682544c56d0b2502ee4268ad3109d011e023804d008602ea206c2fd081a051a543c0cf04d6130626082528f0f1e1c08185da950b0154541c5591b852a0613280cb04a129fe33f85fd0ca1018e0318a1c94fb022c0f54a798f22174a53bc34d04de1e6442b4a6d84ca033c1284a6b811a1402533ca210f121c72527c1f1149e07ca532c0db102d298e64d82391939298626a84fe8c83094452c82568c7b190431e8c9b193a324c6438a7d1909297e2e581710b91296e1328a57838a096a529c1d110f508ce4958233125d29465138595158a166233ac9f904a119be6b48d6b0fea2882336c66d0ce90c9e1938674862b0c9c33742ff85fe0c5217cc2f918ad233e15c8c588ceb233c33a4487919e386218ec4871b7e375218dc31b0f520c746a94a4d8636353a469c31b1a99121e24388d2864b3764192498781ba28723abc0dd143909de13b875714350f5606e8a1c86830f541a043399446255c4a989870f3a0ce24c5cac713151dce0718772945309943d6825485d30ba41b48804927b201c49e49a5883628a2207c801081d20a605f88288fcb1f9451348c7918e289a487c4031009207e51389bb11d626922a8c5511441073e00681ce8ff70bac3fd481d903a243a228ce2d1c5e113c22846e7882a1b9a2e8c5d11449206e10a8a25044a207c40d45278c46149a525c56d06ff161c1bf411f943a025c08f4a0d8d4628323a4c28b05061d2450f4a4993ae166208dca1d0062296408d4a458a7e25e41fb4a439382165a520c9db0b2d28fe2098415048d28f651384f7095d24f64fc893c947713dc1544a399376289a51bc793139620ea51ac5ad145f1d7435a8712945b1e4c5104a2b944e20044eb87e49453289c47885af93ae0e72068c8af07f6094c2d780d114351fee20987fa9433375c192425d84ce09745184a17819e04022fcc5f90b7128564b0879912a5284e3f6826e94230174018414382b2050c33e4a0f838a25a2207c9c1081d25a613281ee881f1a944b440fd841209ba07ac0fd14aa03d2206c40d081e091a506c56f1359282e1f583b881bf037c2dd432b917e0caa504c0d301ae091a503c7930e3927ae336866e86b30d644f58a30875b0eb42ac8a24940b22fc4564045943a047c52384548087010c02281ee9403370c02ac8d31ba6121a027c9cd0a9d0136026805503dd011e023804f03dd1f7e34187de93ff1acc3588260875b36ec1d68dbc93fb2f2c5e48131143927b64e285a893d735a44f58d6a86b335ac6b4835914450d761ac835d146127ae1ae8a228c37186c19148e991d2063e3db818e8baf04b42eb8a1a93d3287c2c2870b13cf178455a85e293cb169c2b586a31359275629f87570c9502b60568268809707ac02581f093a7287c642855d139f323c65248e78b5e239a4e6c8bb144113ae10d84ea871f286c060838e93930dac26384b6937f17f449549b98cfe181c33d44338866287a1daca1f0b0e1ae41da49b3901e204c13049ad9026161c2c94557993632742ab870d14651f8623887e08a9732ac2a58c85191d26ae2b887ff0f0a09ba4d4c8bb100e218c0918260934f095c52a824e87bf275c1ef49a387e220442c4499d81ae00ba42cc80710b1266612380cb005d0a8631785330541265615387c104dd11462288a309323286c462853f0b95263e05e80bf048d26364678e168e871d0c4ba85a89317048c45487b70871262604584f0930315d4137496d8b6616c4130469d8116023434e41198232294c08d496b81362132373c18d0dcd25a64ed89ae8f2b124424489d712b10e6e3ca8a20872b28941cd8a4b07291266030849892cf07fc454494d92b22adc4a9492d80b20472047c9bb11d624b2046c08d011d251e0018268868304841a084910f3a253a49ec6ab138226ba496c92d156224ca49cc6b513b226ba498c09b07b1247e512878b137610ba48ec79b0bb5245e4de89ae921f23cc36c490d80c22872482c14b11ef09c40f548e98b5a239e46288a88db31ed436c48e586b628c2471c1ff11760e4a470c261071a1e6c3da85da91bf0a2c2f243c7943614fc1e348dd91d6275c4d748d78b9e055c112826e8257033c3f5406b83d601ac0f74129825204ac518483392f22882164ca2709860b2221bca2713b210da363ca271066107436384f69067) (ReplayFast.packedGroup 6 0x2dae36a895496d32c74002899493a731ec4e94b2b800a146a4e9cc8513a6323c5954b679b5e2802509ccb905fd1f6601b8c7b191d01ee03d85ba827304e451845238a460c823bbc7d91425158e347898d0eee158a59ec263038a2cf25b2c53b0ae12d8e3c989bb0f652d8633f85fd0c9d17e630885f88b2303041328590952b151454a4b5f800e34fa5aec185154e128a5adc3cb09fd2d6625e84b296af17b42f74b558d421a8c1304b5390c2174208cc119143901ce127807304a12ad655a867696a31d7c2ce4b4f80c600ba5a6c14d028d2d2e14180db049d2d2630685b8968f036c3bf488f90c2223a59fc6b3167d2d1606d841e96871a0c29c864c966f16b420f8a1c870330dc59b415582aa0e025a0c1c70d6a098c1284b3f8b0e2a2259ec2870a592cde2928b3696770d342ba84ee8e4715e43914329899615cc1944b398392265a57ac80115e92cde2bf8036907335546a58d5d10712c863c984ec963f29e419a4b1d993608f464e49978296051a467c54504dd1c96513836b0e491ebe2d585350b911ea637d86f90309187e37e826e8973097c3d74329887a02943e943239c3e38844cb42fb8c3e0292157ca270972136c25940dd963e037458e88cf06461ea4157832905f6374243ccb1d01ba21e22b1cb210ac517be58f85ee8633037458e83188ccb2c7c332449b963e126a0dac0dd03690b6658f80dd163a233c16c456981ba2c742b4431181ba2c74188452581ba1492291c0dd163a148a46ac0dd163a235215bc0dd163a0ada14fc0dd053d043e06e810e806f2c7401b4309963a03741844629963a18a2005cb1d001631b46414619963e2c7406e88cf0c3110f6590843c814b2c840524b35963e3622599cb1d18d52cc658e8c6894f72c7c6c54723919a1c8a25aca27096a29ec2574b2f8c12258c56747718df21dc2003cb1d163e03746aa8006965b00cc6424b2b994e31c42a646cd8d9a2ca64dd808b14492c9e11a8a308bd317a417f4933829a1df2056c4c9084a1e4c499405180a200f40564b258f262bf2521ca27100e290a591c1530ef92c8673c89e31cf52c7e6bf88151b01152e64a854a89331264511423d847a08e41344b1d98be071c63044fd943e321c64984fc9637289c1b582c8963335a43468d6a962f0f745104889913222242174b15931a3892589c11101e61b543cc894c8ddb0a0c5048254831306243764b118bd60c82113c5ab118a1edc45542098412089c4a646f185e61bc451049cf98e200cc63c89ce961f0a0c06d8764958f0a0c0c3826b0182096a107c20f045225320dfc1bf158e1292427c85115ae213a586c2d308c1176e13089b30bb52c2e179871714452c0658080dd97162e3406e8a1c865f31ec647832e9613234c6b04b078986101c1648a7b09692c1604681ea8d4f1a9c3548260960705440f64b019772043a57fc4070e792bf651288bb085d2bee13f826095f3071c25747c38f861f1c2e44acf92aa2b3c4ab4af182e613ba574c18d03260d82167c263038a0b3a573c06300612b4e2d586f0958b0bfc6528cb8954b1c042e34a55838a19021d2c2630749036606c859a81f3286c07c80ff03fe219a17fc8cf05fd0c8646783208617233c1854643919e190a16bc8cf05ad001e4678006935728944e084ec81b32b042cc405b81b2016c0174969838a099432041b38f6e06ca46fca2105a614fc3ff487d9436233429f85c890ab289c4e088010b3d208e6b188548763289c40383b08fa3289c4fc88110b351f3e654854b0aba1f423e6c2530982237a0bac175104e208c46b477d89ae07aa366c4c9137a07aa28ac37909c62542255c9e10b0e02ea252c87d14aa1df219bca1f0f9e2aa43e6432f80663292169c97b1441087e4a78adb12a1024e578836f05a6027c25284ab15f2288c5528a21043e205404980010c0228942b7876f066e22ec5698515065e287228aca250ade1dbc25182e10d9a19fc30489630b8d0b4e2508af1011a12ac5528af904ca07ac30189691446288410f881506de2894049809f0002275c4d58001013e024c044801700220d841b78a25102a12ac250821f154a2bc457c808d04ca07ac301806b1442267c0b0876f143a03045628303143e10ac309886302660b4c248851508cd26ae1a58af513de28740608ac50c820c0c1d78a1f0c620a2c1978afb110e0984383870d0e0614dc4d583a095a7061c23a845f12f62b9a4d5c54306f5265e2538e308a2b267c4cb8a2112f6288c45d80c1158a291c1978ae9075e287c33f828b08560e843db853715a615c44d5805906aa145257dc15f08692be61b7801700220d845108815000227e451288bb15de2bd257bcd691ad6039c3f14af593762372579c77b14d213a2578c36f09e22882577c98b0d7a25b2576c28b07692bae3298aa195421942197c0c10d0614f41e0864f04ee25ec43d8255065e287c14586fc95d303045628a1f0856218c09983af05160d22552c00106de205450d8ae9154a13c45104aa5944a15b43b78a25144222ec4dd8a7912f21e4c55282b50a2e12fa574c36f144a288425084ab0126027c278808d0af2061c23a826308be07ac4bd860315cf23ac1f64ae58e761d1c5194335866a2892552c67f144a1a0c55287de95c71a04342837a95c3001413742d381820b4a224c48908912b4e1f885a1143a114c13286408743)))) (q (q (ReplayFast.packedGroup 6 0x289c35a8a409197232c4db41e790b60d3429e81e696df01545b78dc287bf289c40083de925317f449481dd0ca926de4f889b70b510c1e51087b7060d01b603681e881df03bc0354bef87d628723b3c7fd0ecd28362d88a0c97db286c2bc83c683bf288445d87fd0b9e0fec1f8890d03be223c2794beb831e235a5f4c2d308cd2f7e0c98bde8f431e845104b598bee192a56ac41116b12b0e71d85288feb0cbc2d8818f15a91bce3fa8a3286f30de437941e783ce19322f1c5df0bc62b0c50f4049860201225e2c1cb0a092b563fe832f175d2ae62d985b1178924be2fe8963125d2a36510818f0e3917be54685ee808f0214023415d8b6e057432741df8f3a16820d5c1ab03be177a4aec9790fdf288456a88090206063c1834233944222ec1fd87b50b1227dc4bc8ab90dd617dc284823312ba1b5429e85b702ba1fbc572865497cf018450e4be58bfa24a255cc8bb031e22ba0c6c0c11571059e0c681c902ce2d325f1c97d08cd2b8610d8ae097c318c422e4bdf831a091a570c15107c12ae60c8828714b516562cb8adf0b292566652830a847b1c1c570823c92ab256455c895497bb23bc30889569487289c4fc8a4297b735dc3324bd99622157453d4bd794f615a42ae8b10945b28b42da4bd595fe288a5c7c8eb114d2d6e203872c8ea715243a985e493bf03043f548a7943e27643098435110e1bf43a9c16d0ea506be3e088a7035d1fb657b8293157d174e26281c5095d0cd62e983348b3b236c4ef87610b39174e3c685d28ea7255c3f6875304dd2a063d68a8094a31aec52849959622134e4ca800316390c5e2698b5a860b0c5c18248239a92126c6ae88230cce2b9c59989eb1b3636cc3478daf171d2f4e17e813892730e3449c468b943e1d7434f868a9713399c25a84c5172d27260de89c896a717a45c482fe8aef15dc5a94bd18f66235c2174bcf9b860c9209cc0c102710a9e153851a979b030c5054a87830e2a1a5c5ca4d1ac12bc66e283248ee72e2c55f46f9917627e43b944fb83aa13ea345ca1f0c0e1be4345476790c21d9a554caf10bbd1e7e377879e85972aa41654bc78306265a5e2c6db0db31b641304bc38b16282a5e0c6070bc92e562ba8b94977f26ec59346898c261bf433d868904dd2ef61698516907715d4430883a9777297c1374bb584c607aa5d9c4f30b6d2ec66a58aa71a7d296650d853b05621402167c05d005d095e0c382cf14b2095a5d7c5b30b6225b436d878b8f1624722f9c5f30b712eb61318bac97232e4410f431f899226ec257430f861e0c7a5d6ca090b1d1d8e2b684ec8d170b2c55487628d131a243458a32960b13bc2648b0495271c94549846282fb2a4c257413984d605f409c4bab821e0c4a5d4cd7716652e6e6d385f088c70dac2314b83898e022c0f74b5989b22d6259ec17d16791dce57a8aef0f6a1e6c3b94b3f9a7e2a9a59bc56d11d12a1630b8a84964f23ac49c452f98e231e42978b8295fb36d46e34aa78a562cd4546cd550bd929ee638831116222cb446a420d91762bf455385d4812f008404b820c8b4b169459f42ef9936327428f8b26835f06bc624418183022cda076ce2d12ca38ba066c0cd05de03b2206c017002610323c3c013002a2a32072c7b501ca1e1a321c1c514d9038607286b701c10c6e321831a85af0b5c18d46458c86191221ec2d70c890c5e21e8316861f10f4187466594f619925bdca7b1b412cce53d8d9e85f30be459942b985722cca185ccbf06152cc662a8b30930320444c04b639736289a378c5ab0de12cde0dc8b7a96432c845124b0796c628923d7c7af14352b4e3ab8b36958f074456349d3960e289a056c97b0159243651183f1121a0482232c8f108c9268e1f589a28ee703143b947b985e61ee22fcc8ef0bf11c8e3918a2488071edc56942e988060ba22f5c10b14390cbe35888ef0c221b820b1c32f13a504f609e8162864317ac190492d943e1acc2c3875d0865049e50e8127125914c62a28530974f01fc27d4ba580b204d416d4b9f898a12ba5cecdc71b4e36ca15fc2bf055113e604184f88ed3161c3b4407b81aa025403d48d191a227b246ac8d506412d463ae869f0e7127764ee8b508ae732942f4432f8ae60cba3c8cda71b5d0c661a686d50f2209ba17fc31905fd2e6e261833109692e662d385ab04c1095e13181c504ad1f2e26287ca972f387c70784a70ac52e5643085d4972700dc2974b918b0a212453b4765850607443b245eb8ad200cc2f5417782ee14025c7cdc71b86286402a898d1c2638947108e331c620ca6294851d06511e463cc87910bb12cd66ba8b348ae72e2465244cb9c2614a471084cb1c6210f42b94b8d979604d45e44139850e096a09bc13702712e2e14a8af69713157464346a18d420c825c3c51b16bd2e162438e2484bf097c12d46a196ea17aa2fcc6a10bf105560aa85c8874b0a0c1d24b8393a600cc6524b81997a0c2a5bfc1c50c812df66298b308d271a4c4ca4b7b829605a20d7c1af18952b9e6b98b348b03026c573450f8b02143a5bcc1c90396091a2ffc60b12c617fc37c85c694bb07b452e81ee96ef00dc63d4b75806e15323e9cd691ad619bc3f88a328ae71f4c28e80a58ae602925b9cd4b1ab92dc602a8d491b8635745b7cdaf16db35cc59a8d9a86ab35a41aa8d6a907320e459a4b2193762c823bbc6fd0eed) (q (ReplayFast.packedGroup 6 0x127c4dd8793100e2abc4bc892b0d3a180c13281ea85f30be462482b9057630945378c4a86ab0d54512478b8f16288a3e2c7c50f1a1f1c44d4b599712289a57ccb591441207e40f8036866b289446683348df3201c37c49c9836e2eb204cc1bd01310ade20889c882c70adc0b1405b97be016a4a7c2b7129d039e0738a2294b32964510485993f221622ddc1cb0b752476476891c95ab1a9457c46278e7e189a20ccad5144d059e20c81668ed3200c3b4446388c6289a549ca93144d2c965ca8a248aef15dc51249dd930a2772574cb2514491036007840c892b289c24a84ac93cf279c50f449d893a289a040c371010101e605e80788597287c16585e483bf25fc0ef470b95d2289211ec70b047906ee0dd8ba690530bc441445a5900616923bac7751b7529265248a2681ef0c0407b47f5899226f45948904841b083451241e5944e27640f245658aca1fd2534c45d14d2119a4c9c1c70992264c2574325864a370c6e285591b2617c25a9c74516a50a664c182988b2b16545134bf191d629225f3c295004d2f862fe82b4977f22d422e4bb58c06052c1fb4bb193ae215a5d7ca2302fe0bcc247845c964709dc3a2825485ab0b542ad4a6188f22982539c15309ae29cc59149c989c627223bacdbd075a1dd2440c5fd11012d963ef864e953f2a7c2d14b5984de13cc5b2489d913a289a0fbc7450c5a07da5a9c62d14fd26de51389f9102222764db8add113928ee4de859e89f728ec1234081810213ea1a5c5f706952cde07480f109e62882596c2d308bd12d626489bd09692b862bf8b7c95431634274428194421e241404a7d84ca131c0e28a7c90e30714263806a90d321a44388a32923b1e2448e42a797ae0a9c58849ed944e1a944ec839c85b3288c24482c30b41037616c861b01ba25ae2ac8d92929f058c50940c9944a288445d89bb12f22c9458380c89277023404583c688ab25ac22a492f9b8a0152313c2770c4e07aa48bc6ab122d24a652f87de86a30d4410c490d811a01aa47bc603176923861388a7c8503204447040958b1a0a0203cc09500f123964de88dd9022237246ac965011d1d663ac875f074d1f3e24884890c1e253a1f0c27109d6011c0a783e0861331e427e8c950f9d058e5808623187e2df463d830902c600da468c62d05c1232e29f89790ca922f61e28bcc90f71aa42c94833919a20ea237c46f08c1207e1888b529013321c46a47f991e2101c2cf463380fe18ca02dc24705ee016a3fbca1d177220bc29247f58b06164a3f7c4410c5a194c5728aa08ca718b422086528dcb289440486e4879b0f343fc45bb801a0cc404185ba8fc7289c4eb87d08f0309940db887a8a5f31c450f8c8700660b6217fc8bd13d900de5808623187e2df418980370a5e31c418882ff165a17a208cc8b50b21039629e88b880bf039402f81190ffa013a2aaca2112f228b208cc7fd01ca0bb43c083f1143a01842d68a1b14420bcc3fa8baf143e0a3c146858d0aaa04623c5c125068a15d4160c2c106750396072805f07bd1c662b6887c8de71fc4379465195c2011a18bc47104ea0c5a319c15311ed08d617783510469040e31a8633020614422bac35f0fc5147e0d8826e81cb039420387168473054411c81e887d30fa4270857c8147048405185a08a23286c59b83c6858f02fc0174231900e2efa116c49b0ccd078e2fb88ef125503960728a1d144225e43c98a1b119a14fc2db874500be123c3fe81e307d608b424c851111e224bc279422d9442286c46689790f2614fc3a2848f07d612645f0851114a205fc22e41e3943623343a2853f058e25e4468879311d20f1c2d689910c6617dc2ba832b045a195446d890d0462078c2798a33138624a2288ca1b0b5a297a1abc4eb06ae0862140c829048d08d664d8c9d0a3e2c7411a835711c903961408a271002017c510897911761e4c18380e48503063450e40e5944e1e4c288881f011e23ac49d80e5087108ce2fb818e83bf1d1c465405f80be1ff40ef8a1f13f2289c38c8407083a106c478828114421e4c5568a1b078e281c2b68575111a08ca284c6eb16b112ae39f86010ca10a8e2fe89630a110a060c880cb0502296a0efc05f13f2289c38c832f083a23c43fe81df05e616343c0878b144220cc13f887f054609820efc1df10650a8e3c9830683bf017c4fc8a270e3227843fe8407065e23c42478a2111761e4c49781df111a063c1d084ab0a7a2f9c3ce85b70fee0a8a0efc1df00c228721aac7ef17a1039e5738bb106aa039c58e8b1095d31ff44e1885f16491c6638c82f3140e286c50e89f9031a289a38cc48f0e3126fe476878a91371f7c326482d917e2c7a3c0c2f3139a0fea1dbc6830c9d017e02f89f9144d0de64e084a2819328843c989bb145a235c29b86bb137d017e17688a111161e0420e80c915d20edc1b0883300be00bc1808a2c819322845f880c912f22882064c781083a106c064840711e2226c445889511420bb42478a1d07d62a2c4168a210e9a1e4c497834d17a20ef442b8379143d2fc650d8a068ca72b94329474d8e9a28820acc7ff02b1079e42f81e6940f28844668a071441223e4f0888e95171e745454aaf93962aba1d8ca270d5627e41d84aaf92f22aba5d9ca270d5627042ca404789d6011c1344a51944206c45d94a41944e26ec52848f592f217dc47a83ec936f) (ReplayFast.packedGroup 6 0x180c4cb85108db326cc2c388490db121163ae8171091228740608a1b01a6036c0ad824b0c1e0a0443b87af049a0f541eb845d17e621142c3858509120f5c22e8bf305a62884179828f118a165439a86f114ce0982422c2d314420bcc2a488eb118a18545138595028e1cd4390860316721442168c78f05a11bc651085170de21e3c4674171943a2114125860f02b60a0443b87af049a0f5406080db1436184c511875d15b623bc47685490a16161c36d861f144223140b883d705a62b5c424821f09221174510851705e623e42a7461f8922123c4a887990dde187a0b8c3d705a61174510851705e605c447cc5350f1e1cd42b8826f02921bc2422c15b0496183c1408877108a23e43ae861312a621242a448f9943a030406d860f049a09241ea824311f2124450d845d14420bcc462859501a227e440a872691f3092c3078281108a184c4ab4845943a056c125860f050221dc3d7824d04920f5412180c101b6286c51088c512c21d74219861311be288c2c2872904de14ec47c892d08661e6c4248937108a1bbc0688baf0e6d23e610f819905e616542b887210e21056e0ad8a1d0182286c1ea89f9145d21f6244887c91af0bb4274415b92b6092c307886902b60a043d7824d14461e644b081110c2625344a88a2103321e3c39488c505e6145c46b88f90db5256e50d80c1143923e62c3884e90fb0bb422e415b943a092c30788770f5e09341ea82430182035c511849504021d741eb82d31442184c50d8281118a237c43e89e508d2063c0ad88e984de1dc42c286f491bf286c0fb87450a7e2eea0cdc3d717ee123c0a381a70c061d140cd8a45144121de4748a251446183c126887713c2237a43bc7fd0e6226fc4ff8a1d0182036c43b8a1a91d31ad435886b30e62183c12587270e4a205450e80c1143623a451048df8d6a289c179845d0e2e13a4248813a91570bcc0c7845d092212245ee487d944e2a44263814b03e11ebe3d78a1b018228723d5c5590f5521a651384e3092918161618a46857f0aac15f45f38c0a17ca415ca2713f20f7a3d7c7450bfa18b433f88cb14411c3e130818f12b50e8e6dd83a31b791b5e5118d5515ee1962325c4131411183e3078a27083a106c5048a1c8c1f27e447883d51442183c06d8a1c8c1f287406080d701a6286c27b88c5144e1f8c091881115dd16564558ad71151147e300865482e32314602415990d236f2081c10301a62872081c103143a035c2054103944205c408182ed1445040e50e8171049a092c1ea82430182034c51182f30b1a286c46283d70e7a25ec46f81590e8a14fc1e38a5f0ae202340a687110efa09bc51281b10e6a040a0bcc08d0f5d05c60b880db143905c623a81710e7e09345108b2d07aa05e40608a1c82f3286c1e3853f118a1b5c2b5864b11361cd40bc41599442231429f873f13220f1c52f856b02b21ed40bc87ff02b61cd428f41599442231429f873f11361bac2fd85f50c9a063c0ac4171849a28845968171144a092c12184d7127607ac2ca8a1b018228722cac7450a7e054a0b8c24d049609241ea8243181a286c0b88a1d0a5a288459684750e8a2fb443e853f011a13140f586030b2a1cd4325459594361d1408189790a2314fc32542ad855a0afa24bc9e313b612ca23eca1f0e0e1c3a0b8cc0d049a0f5450e80db0c5a289c50d88bf100e27e46088a230e8a1334596847508ee017c2ca8491144214444c883c70a7e23e43078171105606c42db849708f930464c58a20981f066433d4c0d81822872605c49114d105a60a68168981318c422e4acb959615c2603c76f16912af6300889a8c932af43244c05831e22aa530c3db14c1012e0a6801716f213140254c038912291a285c5e502da15220a9c60302a60fda23ec26f0fbe052433c41dd83ba16dc23e850a8d8b0dac3624c01878a1f725ffc7ad14d92ff629b855497f714fc40546e9816e063c3744bf985e61ba451048658d06151433c485781e603a43ef864d0a7a2882348c79910ca215a1f4c285091a0fa214cc7f30d220a625fbc58d0e2d2fd651389e313c212cc0e88a1e97e7163422e4ac190222b02136c26d09fd000e01380030ee92e6e145875d04a52ace5638a1c8e530b4c1eb428193c6276c24a41d78502289c5f98b9b0e5e1ca439981870b6216cc50e8ac70866026c36d8a2310521cdc55981d703b213dc2c6819895671e1c27b819905e61634510828f12da256e4d9891c8e6f287c219858513c2184c19b86fd04de1b543cc895a850323ac5fa8bf30e5e1ccc39b85b10b66239450e8a7d158e180c50f8ab3050225b25fac8eb0e5e1f8a5f9c5ad14352f7e0458870975b289c17e82c8974f289c17e817c8b9b15c456585cc97372e6c1ea8187143a0a1c3e34b9f883a0d825cdc72f0b62289c2d9838d0fc52e5651088bb14592e261768af2910322041374ac193ae2924560859a84b309943d68258953f0154537cb9b1b89295e176828c8d9b022c0f586cd098e1662374c6350dd105f6513817d096124ae125824303dd226e375864a8f8f098c52b41fd93c627840fe8a1e8b5323344e289750e9616a220ac41508b90a361b588bc834f0a3403081a685a3288454f85ce83ab09c416841d383a607542c6421d836e099410e418b973e289a0b7c18b02de177a3e0c82f143912a601987c1143d127e47884070952))) (q (q (ReplayFast.packedGroup 6 0x29863a88bfa94bf14dc4054a4d86262dd2521ca21144a1e4c4bc8be506a9245e29b89168b9f1e4c45d85ce92bb28843c9895c946b12245114a338afa171a517c5a71511284e6428b7493e3287c3ae85488d2b258c34a8aa48ae3288429f88c50ae127b650f8c870066323c4ac410f821e2df45988a711755273e25e8658937f15fc5bb42d78c520b5a30fc4890c3d06d625e81b4932f35e459949899af22dea332cd790cc916a652685a892c329346b148d391a616a24adc8d31ac50c2e653830a92ab329c50942f985f231f24a9c2f918fd002e17c800a85730ae463e492b857231fa43cc2b90015153643c854c8a4f2c0429346239602188a087c10f0a4d24a6169849108cd0b7616e8a1a905725e449445fb820a17ea3f1c7e3144d207e5aa882a82c7058c40f476993f228d22f4cbf1144d13962728a2087230e4451341b98bd2289a0adc9bb02b505a60dc81688e87271c3a146e993ae2fd213ac27514c113e605c86e888032b0451340998802026206ac0d509f103d607a8a1a81b3036451345f391de17ca025c00f00951a8e35187689253180436a8793139624d228fc62d0fbe147a32ac7b5101e24722fdc7df0bf6195248bc73f1579193647589ec85af18f416b44c184d6130216bc64d05ad202650f8c87006618fa25ec10f0c4508fe50f8c850aba0f52054c73f0d3e02a41a5421989c208620f8c4bd047e07c2188c3111011241646285ad0b2923ee40089bb0f2620ca27cc36d09f103ee50d8b1701f516ee00985ba8697288440888fb0e5e0d2a47dc96d0f362ae247cc8b902820d222a8c5511445115604584c703910b6e16d83f108a907260e4890490132f6440446118c221522077c34501d603ba470c10501d20e820a7ca63000500fe4708271029e09a41a2803e86c70d8c1bd83fa91c70e6c27d45e182d605cc2f048df9442168c2b8839b11c5233e30b8a829193289c19887268d9322d44d3463b8d92119c31d84910df922ae50e80c1024d1bc63788a269137364c30b8a6e90ef1cbc4c548698182205a422ca07143520b650d853f14bd07360e68bd08efb022c3be47578eae16b4127482b84c217d46034823898e12de20884b68bdb2cd46aa85ec8a07022c035449387de124c2814649832e13a227fc6490c9d09ce26a8273078613fa396c40b0e590ec651383b115be290a3f1c9db0fa310ac2cd47af92f20a8a3a5c0c5016e25e429b889a8e4709dc39f82548e2f034c27c470793c6275c24a46ff87d6036c1b583b88afb1c1c1108a1e89cf0a0c24483ef09ce15f237cce3b144e06f4733830d172e101c5ac46f1882221a2237c5a91a7e234a1a9c48508dd04061a98350807f00fc08045058f5a141236ccb21144113060c384c08cb330dc2bf82408c9b0c245c0464792521932256c4b3092a12b42648a25102a20b230ac27d04bd0276462809c87030e042a6460f97ce1dd20acc1591b7517a62628401096516a63238d551ac11546030848f0b41153e2478bf286272c0418944e595961542120cc3f16f908de1f58a2284570904115823714651376478841112990e4647587e281531d7437f405180a20d140548390850b02344c4427984f20a14518442f944a1ff421743d5992632a219bcb8d16d10a063038aba849b289c0e88868849727fc285424989ee1c5a121cc710066148a0cdc9f30b5106063a589f11191056e2648b290725040e36a895481a30934125860f01a2287c0818a1d0182034c50d8a230336123c0b28bf28207040c50d80c11439040e0ad8c3705f2002c0688c87143e1ebc3078103049a092c1ea8243143a030406d80d701a62c043118c3f15c231fc27e863d0492289c186886909c6205451284b3117e132458f81f703022a84511424984922884140846905b90a0651384c71522288c394874505010b763a08a21118a18b4300853f078e232c52f856b0fbe1e3c54642818a7e24ec5da81ea849338ec51288bf0ffa15646c88dcf1cce383c5108d3f0e461e4c3228d55139e2c941858abf11a619646b0849b1aee2ccc33489eb172e28646e38da71b65083e2b6818e82971ff40a58a2482b727e469f8c3705f228840ad8ba11602188c61f8ae118fe034427e800b0c7a191450d8e3b190e287c3d781031c1e092c1ea8243041e183c12683d510222314511854f09b9083e70f84a711d6275c0b88a1d0a36036c6e78811118a1be45118d551772245c46f8a251b260e0463889cf09ca00cc2a6830b00061fb42f488d31b4e196441141718f32083c10482dc82b7030450e414b9022205439340d1944603445128a1d0182286c45f85a50ffa1ebc307824d0eba0f5c169815b1446183c12680d1144a28740608a1b117e169443b824b09922b3424b814b0c5a0f5c1698a2102ae22ac0c788fb12262d220a5c0d1144a272c12589bb0c1e13242598a23143a030450d88bf0eba093441580d30ffa21dc3d78243069a13bc046892b03d60804316860307ae0b4c0b8858d14421d140a5851082e313a438b845d09220cdc50f86130866278437e8b9082b72c7c510874d1616063c3c9853b0b6e183431b878481a3288c0b8815b0496183c14088770f5e093412483d50486211450e80c101b6034c50d87d107ae13a455082d305e61d7451088c50b2a1cd439080d10a6a297c37840d19442231414789b301a21b642a48615028e) (ReplayFast.packedGroup 6 0x596510873f0c0205943168aeb0cbe1cfc300874b08d21954353896d0e090186030819305e20b1a0b2ca210e7e18043a589f9144e202c316830115d61a1c51184690caa098413f892d032228742478061034e05945fb858d08362662404c587109913464d7860e84db11c426883db04d91fde00588088d432e8c3fb45278a4e2c422c1c9f30b051a5664286a08c17182c34a48399a9212b625689888bbb2f2c2ee8bc88acf321450f883915ce240c5eb81050acd272664e857d1935271e01180210bc526be07480f10c69230e08881130c69006600c801b0bc51d0e4bc8a208b9f173c510452b9a7e2cfc295898884930764124458391861d0a2b3c9fd0ee505262c1856710f505060a481410b6d158e50c8e670ac5265e45d842e900715bc40185d092ef2e4c437495d8bda366a0dccc3f03711bde37b82ca9137321c44d8a1e92b71aac4fc88e4928b2ddc4f6494395ce26221bcca2510020de2487c2eb121d240e57388391632240a4a0cb8b10a50eae6dd83ab1b7914366a4850c91372ddc44d493f96ee2e4a498c2950bc5245e4fe85e29207146c5eb450d92c2143228ec9790ae102960528e3b0a39025e50f8019012d240640089ae91db10445b548d1943e321c01986a0919f1314328485390a6265a459c9830cf5226e647886f80662b12038cc71042d0156038805490d7137c26c8a308f472b8c3d140e592f229fc3ef80e504dd1e9e08e893100611cb604587a68307004c00781830e590de61bc8a24908b03fc07d8301145908fe11f8c71061120366a4895a82cf018c0b347d18fbe09bc29e84fe8ec722a41798af3144510fe21f83288dd71cfc46846e39a9614aa21dc9d9087501c6467889a80db01c4036467996ae21cc3b946738912119a31acabf1441178e57b8a228b4712b433245a18afe2eac5ba453384362c0a293c57f16e914364cb84ad9aaa3572093ca1d07d6049a252c49108cd096e0c3826304b5124e0c389c889172894406876288b30c445ab444384ee1cfc1284025832e0092212c601138e25dc555441992f228820b5c16b02e6178a19dc52716fa2cc4538831285b7022c600422593b21f4210bcb93158a25540e9c033142506e65be8835021d02ee45b88b2815f2dd441a854c8083288c02081b9143e074c05d8a25015e0bcc51088bb0289074e2c386da82cf0184339414597fa2882057c1b9143e01040a280bb144a2514478848b127e12246048a6910ca119c16980af0372287c0208585063209bc34687fd08ba06540cb8a1d11d6289c4a08a77148e0fc422182c302420bf45048063095a0fe450d828b0eba099412a41458b0e1b6a05dc1d311d623c424a8443088a01040dc8a1f144e161c36d827b0b0a12244a088ef11da131c5488bc702fa005c40a8167120223f44818a21031e14dc2d180bb0a6e25b437584ff09f205140318b61042d059e47588f1008206e450f85870db609ec548801711de28840c780bb008206e450f88eb144e161c36d88f1092a111413d8a91178e288429b8979098e05f440a84430b0a059c483878f0fbe13fa0b3ca21008206e450f85870db623b4477896d09f2018c375853712f2063c2c2848911d6289c4a0893f0b46052410b85fd015e059c555421789e609bc19d83f11049074e47581c5144d06e64758a27037206f437841b991d6289c0de848911e206e42338a250ffa23ac0208a2709c623bc56d84b3099210945128a2111761b7c521815f031d06e651288eb144e138c17981d3144222ec0dc41db831e241208ac979122d02be5b081150a1901060208a23146a250c4a2894111de24fc47688eb11e202bc17982f105d602ec4b6821711da23bc5118041143e23c4475893f128225144a18a35015e0bcc17882eb017625b451381c5092a23242228bc70eba076a10bca2512ba013c39889f0817728844758a27038a23c405d8495119211140ca8bc7028e2874301864112d209dc5228a1a817728844bc88eb144e28945ca8a070a6e286c36d827f116a25a450e40af944e071420c8a1f1446119c324848b08ba30240ca88c9144a213c05d821710d6052c430885d07e20a2c3ef8a1d0cf2018c16c85a10242282422180b104aa0b6c24980af04b9085e50f8a2300be1d7431686fd137221ba0edca2112f20bcc2f18a1f0a9227fc31a8bf90a6e213c0b7821703b609bc0a481450b46241c27f41db8bfa076c3274217842e08942d1435781a2096a020c9cd11d6289c1ab88f108b2138c0e884b30992093451287fd008228d44a288ef127e23b456d828b0dc60cfc2528a1d0f02286c45f8a2f0db61dbc4328533108a2f8c5b084ac939b23ac513835711e2116427181d1096613241268a25008228d44a1894111de24fc56d84a510d62734422486b981226e437e886e908b0bcc52144a5891612941798844888f0cc45374357808223ac51384e311e206f424a8a251446250c4a0893f00be1d7431689b90dfa21ba1a8c35106b613aa1a8c35106ad010643588eb144e138c51a8943128a250449f88f1049a074402082f3144222ec0dcc8eb11e212cc26488ef15b606e45214041944e0744271848b1812213c05d885d10c20fc450e87df050619e403182d90b422efc22380408af715ec3ef486f869a213a435c8eb11e20934512450794461634283824685370a6c437886b04dd29be27181bd1045)) (q (ReplayFast.packedGroup 6 0x3844bc853f0c8209dc1fb8909124e17f418385130b6a16dc5468407154a0bcc2d3845d08ee1c4424880fd020521ce6388873167d2a265048816889b31c4612833b18f215fc10b43e587ca1132453cbb9143a2e843118c710572286c18483d5114e06d44e48b2a93fb287c13089ff0c1a0b2a073cd551a7e21346a48d5d177231c45d080e7151227f42a64a8998e22e8419d8c79191e34fc5108a231436245c573854d11862bda411c1c506d6208a439c57f11a10a7e6388c25067631e414f8c710afe085a268c01909a1064e3d581931571116669f8a211aaa288c6dd8dbd075a21cc22c4a43967e15fc53d49ed9a7e28846aa8a2318e2186c6dd8dbd075a21cc2bf877314860372265cb151c6624bc26549179aaa25543ed80e68a67123c0c88532914f188c63882b906120f5454481b4909b31c45dc810f18f2323c50e8ba1109a2b144aa8005163a2e342a648a598e22e4c0e9484d821e31e45d08a1b191e2b144aa89c9157520e650f86b5143e1d74453467d857218f22ebc0630cf905a650f8bb9143a32141858d55161206bc0b440b9977228746388d3f1a92357429584ad14f602e45738bcb17920a542eb86348f4f2a9c57380b9160629ea249cbb90926287205ccd3f1a92357409840b7817202dc2d5855282d324c441c409982d202642238371032e2a82105c8b5038a101c26b820104162d345048979083e24ec0a945c9916a14ce2c684cc835f31c441a8c79190a323c0d78a1e887710ec13044378c5a18c423d41b1914a16ac21b4135944604d40db8a2305da135c50d800105660da415f82c503622c8c1418a1c8363052c50d88c50a7e06dc51181b1132217240468533143a0fac141811e826b04d41f98a1c889b0eec1dc43f3836e035445a8b4a823f047c5d282688363275c29f82ed0b56169c44b876f071a09844268bb1129a11343e783f317d2215a09aca1b118a14fc0db82ed09ae16b4068862d0e8a24ec4c8882d0a6606c40688369057e28741f58283026906c650e83eb01aa0a0c45a8135165a00140d88b4304dd04d608f826900b204d43d347ab895a18fc4f688550f561e5a098c131167d124e1538ae08623287c0198c87144631c45888a1d09262932098cae7122e0c4208fca1d0262047a570cc711742286c5ab8ae111860a545318b86835f25540d78a4c92633524498443b8f3610ea38cca1b0b4e1c62498cd551aba24c258bc2090b6d2c0e14a88c30a352bde57b87728927060c39e840909252c060db8283067d054e0f6856104ee054a57ec56d03092bde082851a88ff11fc5134ae198e22d5c4e380190bc62c7457048539752214c4e38019163a2b12526cc37149924c66388ba114362b9c07388c30702146c4fe893095c327f400344598afe1dcc22c48438b46210a153cc7117420c4c5ba82a714350cde59d826e8273387c09c41af98e22e8441a8c79190a323c61b81af14350c2e6388ba1106a31e4647862305720c2450d895906160cdc1c041d392b2074c1854a4d984a15fc5264adf8b5a27e438949018d76240256dc19508291776709861d094e38c20b4c19502d106be0d78525158a0cde2ee8336866b0d3419a49d984fa095221bc5a7086d0a9e15380f313b12b361b7837111692b2e3cb8a19064e17c430d8daf140228be70a8903094e28ba173c8eb05cd273670a8903094e121c4e64ac194022b020a7c14f14012b065c284a714692afe70a8902931b384c48187d7157a2632307cb8d0bba183a55ec4a71c65208e4358822945f121c5174977835e15fc4bb47d7894e23b218ec31d0fad2aee28d854c954b0384552443f84ee0fda191c323087d2ae631f8d9310aa27b46cd879715ce00643074aa588da0982544cb8d1639290e4e4814e93b331c45888337062121566d3863f1b5e19ac4f641af990a323c50f8ac5035e085a41ac6230cb11a5e50c8327090e2e1434d8e330d2e0c3a3bfca2713b61dfa404ca2713b621523bfc8010b2d14a617d830e879f276c404433d9b5e2bf45e7831513b1094e37b89030a51092606083ce83b320d419d4139962a129c52141278dee28040934061944204e40c88a23143a0cf4060877f03b20a1c1c2858d04a609dc12480610602202a541c65f061d290e3478a42824f2e1429440c3943a030c0934a2f8d3628ba41ac835048129c632f8304900b0bac40241b5821e20d40da45638cce1e5c4f5856294871bdc294ce330a520c3a51ac6991399263634d898c8a5314a432f48799c2621e2517c3051c661a5a4f6c9eb143227663478b15139b1a6c719898d861e1a5e29482fa863b370c18e4487890e1a5a481c4871c4d23b64c6869690f32634713466b9b6a372231fcdb30cd5002e005863e8c5318a431f463d90f218f2401c00b0c791cb6314863c8d37399434d46219cca188217dce6505f51bde733869a8d0f399c310465f9cce0bea2c9c08d0b25182e4fc8a268bf723c4476451f8e7e147a112c225144d13e608985fa880b265c512436d900628921a8c72d1449045605b8114820304041a8402585e200921a3c5fd0c1509ce23c827282d310140b442c78b6613e203bc36d00ed0a5e1808346836b06d45be40bb91b202ea0d3c49b0cd1064e4d78ae6825b04b414b4165943e1a7c37b4139943a059409c895b158e289a09cca1d02ca288c50f89b710522f4c09c82eb0491) (ReplayFast.packedGroup 6 0x1c6411983f68173288c03e81351636383c549836b1a7e188c638867d0572309419d83090c8a32c45c088d31c7628745dc8a65017206bc61b8da7143e32146a4857f126225842d182a71aaa05a4570863f1b3a36bc3358315064a04e20a3cd3f122e12b209aca1b14422314263807d12f214fc50e814701720dbc1b888b515a6107c10880d7083a1b1c09a80fd176904d609a8ac8828f28746d38d3f0c4631c433e82b9184a0cec184864519622e044698c7902a630dc189857f042e35244b085a31772373c2638e3b00fa28844bc8a1b0a7e287c64282a70a56051c13b80fd0c62065c0ca8b61066205f451e82c91c3e020c70784a710e2000c2b141479a7e188c638867d0572309419d83090c8a32c45c088d318f228740a98c37062615fc10b8d4912c2168c6d38a1f17723214153852b0c7e2cfc50d8a21118a373c263807d12f214fc1fb86031aaa124c6ce8daf0cd62864193815d082205f424484b306de0dc45df88b50b1a11140a3415d9c7604e44f086131c1e0b24484892712360dbc1b885b512ae22d417983c8826b07e40a340b9898e12bc38b841b083a0a8203eca2112f2286c29f807d0e8a02e451288010f2623344dd8b070b6e206c31680e4817301f405c8135056e0d2c4758a1b144223144eb809994361d144bc853f0c5a026209ac07d143e1da450d407d80fa286c0ae80b9143a036c5108979143614fc4628135056e2d1414183f30c622c8c00088eb13ae0fdc0b885f71732191a09aca1d0172299450f80e114460bb437f83bb07860fac61b80db196201f47078a21143638ec09888d70ef618c409a80b103bb12241a181210f3a0b0c031881d116a100c57d413586d6131c25b84df09b2036c411825d13b104c669f862318e219f415c8c2506760c243228b8111a631e4189857f042e35244b085a31b4e287c50e8bb9190a0a9c295863f167e286c0708a551b26366c6d7866b062a276c51089790a7e387c25388eb0c2619543478d55142a047c249820116c217c45918af105162c541da8e33031e098419485ab0a6238c4013831c823f1dbc5768436817301f45108a1b02ba02e40988a231276131c4fc8a1b0b5a28744d188c50e8a20b44c889790a7e2d4c0fb82b101a20a0c137821b000a047a098ca1b0ed2287a05cca23026a38ec69f8ba10c4631c433e82b9184a0cec184864519622e044698a1b00fa05746e78e0f18f228844bc853f143a2ee40a98c370afe0c4c10b8d4912c2168c6d38811017229bc0498371116a2a8407e8bb5153102e670f84a711d6275c0b881dd13ae31c45d08c25067631e41898cb10afe085c31182b906122e0469f8d4912c22ee450e8a1b01c2355452a80b91b2604c20eecc8711a22cfc295863f13d61a3c6aa813115c2364c6ce879313760a8c41981dd0c6a146c29742b1959207bc301843e854322d4108ca09083d04c669f8ba10c4631c433e82b9184a0cec18486451702234c63c83130afe085c6a489610b4618fc4f58d551aba288450d8e1f094e23ac34781710262366c6d781dd0cd617c450c8b151c660ca47188e211c2628043078458826334fc6388ba1184a0cec63c8313042e352450d813114860a5428d41dd9b5e19ac57884ca826b38ec03e8e0f143a054c69f8ba10c4631c433e82b9184a0cec184864519622e044698c85109a35244b085a31772287450f8dcf143630dc2bf80e1054e2cfc2958da714aa18fc6aa8d9313d6124c6cd86170be219ac578892f1c26240c55e87d7065204d42ee415d9442289447a820e82a7286c51088c512f214fc0c88287102e03f43ab80d701a620b427b8b0b0ae21ffc388826f0bfa0fda09ac61b0c1e27b203eca1d080e01f45108979143614fc4628b0b03221c7407e892707ed02660b8864680fb01f450f8a23143604d404c8a1c826b01f450f8a23026a287204cca2112f214fc3188b61118a20440a98811032a065c20386311442231426289790a7e0264198871711d61ba445a858d05660b144a6895f123624641fb864f0eaa1e8c0ee4153944a083c3c989bb066a17dc0ae41359442286c46289790a7e2b4c07e83f7132220b44848927123617f415885b504de0bcc1018795099903f613b87450c8101f650d8a2301fa28740a982ed080e0fac31880e11442083c06d86ff077601f409a820a80fb101c36282ed098a0ba43bd84d909be22d421487e1010601f2105ca1b144223144ed80e111d6184c32a817104022c8c14583b5031e2a3438789190b560a8403183388403286c46289790a7e039432385ab1549054e50d80e1041e28844628a1d01fa288c26289790a7e101c0cb8195066208444f183230402138c38b81530416163404688eb05660b141bf894d12322a32191ca1b01c21da407e8197032a288c1078a551b2634fc5d0862318e219f415c8c2506760c243228c790afe30dc18988a511a632c410b8d4912c2168c6d38a211aaa02e431f8d5d10220cc410889e3080e38ec4628dcf177225e429f863116c213142538c850ace124c6ce8daf0cd6286419385f1125e121c1918805116a09fc041818f151a054c53387ff124e098432780b70fbe267c4f44323986e28845d08a1b064623ac0b8851a94ab28845038a4b031d0c8e70f89ed125e38545c28322841f288451284f1041e281a081c2770e8a295207eca23143a286c3b48a21118a))))) (q (q (q (ReplayFast.packedGroup 6 0x2334451871c824728740918a210b5a095c53041238b2a218c502804f0f6a063c41f8841107a2d5409786db0bf21f3c1a68631161a296205bc14302ba286c5108153005229840c38ad3118a048c4de8811016e1ab446e41438286288450d802914c2095c50e4143944a05745108153005211a450d85ad0e822984462890503b60bcc354856b1026050c43d856502aa1f0c2c487bf1096212442086d5030e176426e826f092a0664304851482bb2874014815d1436288412b8a6082bb287c0148a1b02a616b43a08a2116a218dc4f281da82a700a45108a1b02a628740bf802912b6286c510802914c228740a982ed144a0dac0bb83e901a21bfc0c383e5078605720bfcb0f14c105761a9815c82f31214235846682ef12ec26d84b082bb09e412f8a3082a700a45108a1b02ba00a45108a1b143a054c12b415d8ea22fea0a9ca1f0e8216b4234892d16a218e43874143943615ac21041378c2e2a7a093c4f305a22be203ec7910cd500be6d3863e805300bc014807d1712288a06acd3f1a9235746388ba10f4e286a02dc57d0fa900be0148a1d00fa2a8c0178127143e050c512402f944601f4017817f143a00a40a98725083a106c2c5846304e60dac26381271442286c17685ad091e2314505835308c20eec02d8219143a107420d858b11e20bb450e83eb13c61264176848f1516288432a8a1f02fe2c343ae861302e224b44a6821f0dde035450f875d05da1edc0d9879f13fa098c0c386030a5a18541a981f102ed03564b1867115f2100c125405b94ba020c02d8301033a2b22017ca1d0052054c392841d0836162c231807d04e60dac26381271442286c51182ed07d616b44628a0b0776057406a84db09c228f40c4805d06a604740178219026e0c045358a5c82bb00a451182ed143a054c392841d0836162c1b58a0b0776288450d88c5024e16b4478846313c601f413984c70caa05742488263030e14b430a835308c20a2451880b314ba293c041819d059e28f20bbc2891461057649686ef143e184c3ae8a1b0e6e1ddc4ff858502d614d40bb85de82a701f40148153167a28720a9c029143a288c510812711d601f432a817915460dac20e82ed08362f0c1dd858b13ae09cc50f83d902a61ad404d8263030e14642968615092214841a984f7051228c4230815d03e105e65108655024e00a450e8a2305da23ac03e8c0b1546054a0aec05d033a00ba0a9c92d0dde20e2014ca1b02a62894014807d14462bcc1798a0682a700a403e81271436288446285ad02a61044263849502fa0dbc1b88a2303122a842228bc682a727e44088762828728843c98a1b118a1d141978719151904e633f85fd0c5a232a014c07d030e049c510802902722872014c18701a21f1c1458029030e03443e3828b098e050c1438a1c805300a41438a1c805328943c98a1b118a1ff45928a23143e16940cd870b13c219542d681430c261bbc264840514f2216c0ae8a1f0c2627dc39881530d1200a4165415d920a0cac0d9884113e100a64c180288287287c32a8a1b125a1bbc0a1815d143e278450d88c50e421cc423e85f314ba05e4387415d920a076c0d985f28287195449686ef143e184c51189e1143616b44628153120a076c0d988ef0b72142c0b888f704de023429d81430a01054e32a892d0dde287c30989e1030e286c2d688c50e421cc428581530daa09bc30f878f02e211945de86da82a7286c29d81430b9504e613180d10b1d04d62748a22824f01f412b8a1c8207124459740998e8a288446289790a7e14245464089804e1fcc0ac407d80fa049c04c8a93144a040c04441278112040c0448a2500fa026423189e30e4a23c43168a1b0e8a28842d688c5017328844bc8a1b0a7e191c3c78b168133286c044874500fa288446285ad078e20b40818a250132131c208817d092a20544f18a21118a1d144bc853f16a607dc1fb83f504de17dc3ff8203031e057c42840999442022450d8745017201f45128e3b0112364c6d380991436288446287450b5a20b43a28a2112f214fc5a9862d03ee09bc45c86d50406196c33189510bf61c1a04cc4a71c3e286c51088c50e8a16b44168dcf1a7e188c638867d0572309419d83090c8a31e44bc853f186e15fc5a981f707ee0c4c4528635004e35544698b0917b62ea42b18e0f03fa242404c410394361d145108135140d02e609a8a068113022450d80b9144a281c5108103024e2872081ca1d143602e45128a1f13c2022451088cd12f214fc3c985b7140e299406d8613113204d45928103164618c40cb819505162d841b087850daa09bc58f820309ba0c7a093ca1b01b60a0c59181348113373c69f862318e20ae4612833b061232c45c08a1b017228946aa8b09144223344bc853f0f2616dc5118a0705e619f432288d31b22126c03e8c79143a054c61b857f06262e4c22688531a92357409a827701fa18c40ca8b6102721bb42ac87fd0cd22c946d3863509e61e5c5738a191b360c9c6d786f9024e02246014139943602e45128d551a7e32c45dc8c2517420c4c2268d491aba288c6c8862318e20ae419d830917022c2463c8b9310a619f432288d3093638ec03e8a21143e32142b384931b36185c3358a191b4e156431f85f114020c9c30d84a71c2a121c12941279c76387c2538559143219a4193868f024d04d64bc8a1b0a7e) (q (ReplayFast.packedGroup 6 0x18c45b08201056a09bc2df892102820b52044cda7144205dc0ce8a1b01ae28740038029144e275c47581710112373c71d857f050600cc2538e1f1a7e32c45d0862318e20ae4612833b06122e046aa8b090cfa10f44698c7912f214fc6438c8f158a35244218bb901ce12b43d5802f1c1e0404318819116c230dc188851b03f22b846c98d9d0432156403e813681fb286c0ce80d7144223144bc853f005203f40ee81ed0b6d04de500817e8203286c51088c5033a25e429f80fd03ba0fdc49385b681a728840bb819d1436035c50e80070052289c4eb88eb02e202246e78e3b0afe0a0c2538e1f1a7e32c45d0862318e20ae4612833b06122e046aa867d087a234c63c89790a7e281c2b88d9303ba2ee424d863103222d8461b851b06260a7c10b80d5005e369c0fc40898506286c46289790a7e2d2c06d86311646095432389d50b56169c25f40079b4e286c510802902ee067406b8101000e287c2bf8c71184a0cec63c80d3186e0c4c5c98d3f196232145268917144e038452a8d931b3625e40388d490c460ae41848b811aaa2c240a389db1446287424488c50a7e022417987b7031e10ac552827f06fe057c09b8631116a2d841618a4709e616dc3c787df056a241c490839c826f288c244824f051610ca044ca1b144200a40bb819d01ae38ec513807d196234fc3118c710cfa10f415c8c2506760c245c088d31aaa2c242bf8c79062601c4421802f1b9e286419380e114aa364c4ed88c512f214fc2b8871d0ffe07b45dc84930e9e1d5407e81370be2086c31889cd13ea2d84044861a800f28741418d551a7e05dc658819d0afe31c45d08c25067631e40698c37062601c46a48d5d1446188c33e843d05720c245c088d31612210c50d8029144e04046e7848901ae288446289790a7e369c00380e114aa364c10b802f04a60bcc3db818f154a38ec127827f0b4e0dfc31888b516c20b0c31a8a4715ce13cc11985b70b7e1e3c5dc8bcb0fbe29ec0fe89270569094e0ce8a1b000e00a451389db143a0a0c51181010912204406b8a21118a25e429f85710e3a1ffc0f681dd04ee1d3c3aa8b23032a18c4376898711ce2d8417582c3115e27d452388d90de62cdc279848313621c2414d421b80fa28641938ba114360f7c6c98acb026e17c430789ed145d001e6d38a1d050605dc0198d3f196206742bf8c71184a0cec63c80d3186e0c4c0388d491446286c0148a270202373c2448811144223144bc853f190e2344439821b05e6093c3188b6104be22345dc80070a361e3c12985b684bf38ec69f862318e219f421e82b9184a0cec1848b8111a63554584857f18f20c4c03888431a9214ac0178dcf14362ee457080071b3a183c56583df1b25093e56d824f0c96117210dccb11a7e2e84311817718e219f421e82b9033a309419d83091702234c6aa8b090afe31e418980711086286c0148d4911a214ac0178873190e0a0c6e78a21118a25e429f8a070ae21ffc6c98bb91b362b8403e81370be2286419381dd0c622d8428d89ed1c7627320eeca1b118a25e429f80fd0eae0fdc416871108b5034e50e80d31445035e51089790f12144a069c191144206744bc8a1b0a7e205c07e80d301ae0fdc51f86030dce2fda003ca231a7e2e843118c710cfa10f415c8c2506760c245c088d31aaa2c2414f88431a92290c256802f0afe29ec71d8a2112f2286c29f80071b3a01f46d78a19064e054c23b863116c2086a080ca2305da12240148a27102205dc510819d12f2286c56d820f143a040450f89db03ba1edc45087b504bd07760148a2702ee067450d8a2112f2040450f80e114460fac06d82ed118a14fc2b8871d14ce1ffc1cd824b03da09dc07e8b23032e18c40ee88b5051209f4199835f153601ec0418a0b04d20f0c03584cf06b907b64bc8a1b0a7e289c1fb8201120e24843b786b90739040651183eb01b60bb4244828309ce0fcc12a843705860da43fd826713aa0d0c5058389070e180c08081ec841f204451088c512f214fc512820f160e08442fb862b10ba2d9212fc7e30856097656e859684a7275c412424b86d21fea119ca2112f2286c29f882d14a21e3c072421b8436289c69f8a211742286c4668559100226ec3c9883b140218d406e89cc8437364c09b85f113da273210ccd3f14422e8450d86170c32364c47d863482a736bc707815302aa2d5c2688a00833735545118d3f14422b040cd8dbb1b7a0eb433c8136842f14342bf807083fb289c4758d551a7e28845d08a1b1c1e27ac0fe81531b362d5c6c98d691ad620044dd879310661ebc2794211944a26ec2af41fd9b5e383c0a9815508b228020fccd9b00fa36bc50c832703362b0422c8136833b061c13186411439055603e815483372e1451a4193871a10ea0c4c07d026e05fe2538696816f2c246c98d490a1a02da0bbca1b144229840bb8b01143905de0148a1f02bb289c4de864c82ab28644c641539c1e367403e8daf143226340a1ca0112d604da05bcd5d032500a60148143016e2ab423482dc8287050c0148a2114c2286a0a1c257143902de05b8a22825f287c2c286fb13cd048e4f086130eba23a205bc029144202dc5f68123144200a45308a1a8247048c05b8029144228743b289870e35048e01480b71436288446685790ffa28dc3c98a1f13ca048c05b8a21143600a438d8a210f26) (ReplayFast.packedGroup 6 0x2742a942a5937a026206aca2713b60352150cba91aaa2c2214fca2713b6204447580d48537098c0c38357067d0a0651386af1032167a11ac22d0a1a08d213bc963050106e624381b884e7098c0c38640833b2c54476819c842f085c293426796da097e10b8b10833b014c0ce852884bb129c0294253894e38c2127cdaf0cd628641938a01090e2e140cd424b8afe086211ac797036108ce58a8052844b06b4401421b85f2200a0d6c1ad12a506960d28952843324fc4378a1312a9085e4e380191639083e6d3820e83bb1e5c03e855903b9083e09c807d1b5e0c9206ec57f01b9082e46d89dc84030554286857f113507f6371895c83f3108c21684ae83db2db46aa87da83cb2c5434c8177060a197c02989651c5d066e029819b14e107766c98b6c83b31f7c5f0826e83632864193868f02ee06c418741b980a6066c54141579b4e055a0dac93f03a500be4ff802e83632c540d7c0530cbd00a66388029053d06b631181d9106906964e784bd0371068e71a8ac2833b38cc310419b9c661a1a029ce331585012602980488313385471041819c2618720bfcd4b12c105de71d86f682d338ec34d415f9c7615020accbdb0c7d055e332863e82ab126c31f415396ee152a0a7c5ed131104e65738d9c826f0a2c0d285d682631cf45114029805225da091c69f024501c601480708207122408141158e8a04e2057c0af070103160628114805300a44df4127832a22d450485ba820f0dc438b40fd866e2892017c02f04c1039e51389b113a2166206aca270d4a28ea05bca2713821a943bf40b18d021a142bd4029836a20d2003c029038a001a04cca2711d616ba014ca27005226f400381c711d6275c1ce40918922123c5c7407180e206b414f4029800e07140148007136e06dc50f4089824e2882017c60d090100a65118007038a289c0e381b7143e276c71d8c850c4631c433e8d3f196210f40e181c1143a02246e78d550122001c0e381c5144e06dc50f89db016234fc50d8007038e070c0e28a27036e287c4ed88110382163450e80891aaa32c43118c710572026441a830917022c2433e843d11a6321463c8c8f0912373c05c89f513de38ec51088c5137626c46c9849b10a600bc05b81870c6222d45268001058614fc4bc80e1122e291c5cc8d9b046601f43a78a190de60c9c2db8923005102de6aa883518f2323c31182b906122e045848d9310a619f421e88d3093600bc244858d1c7611dc43a845d1c1e28fc4f5805d133a00a40d18a4c816323ac1ce40919c3e23ac515839d1772364c04881870322309461b8169061606bc2bf80d511a62c2442184931b3600bc0c440919b262ee450f8613144e23ac2538e1f1aaa163471d8c850c4631c433e8cb1087a039c6c98bb91aaa163471d8ba10c4631c433e8cb1087a205c247853317ee2a2445384611c1e02445c08551148e234c1f781070162126c6d38bc9016e06d414f8c7908f2323c11a8ac481cf05a418581af11a62c2449888431b36215470783c9122a2b3a05cca2704ba166a044ca1d000e071c0e28a27036e287c4ed88110382070c2c68a1b14422314642862318e219f469f8cb1087a0ae406d83eb14ca20d41848b8111a602e40e381c5038606dc50f8a2713b620440e0858d1442231424480fd1442071451381c103860fac0e384890112036c2c688c5036e287c53a89bb136a26c456e8a250b3627d444a88a101ce22d43d68507173609ec02e853f0f3a0f3c3d2812109ca098427986f30c1a1c043e640fd8b2e0e7445088f110fa29a445a80e7041d02e6475861314560b9c0d8839d177205a46c989ef13ea22844d881af093624c46cd80fd030e18c405c81310e3a1d3c48886f3129a2a5c0a740fd836e287c30981c5144e23ac4ed8a75038e2e6c3e680fd09222a5c3a9890b1222055a07ec1b7143e184c0e28a2713b6071c2858a2111d605c42538e1f0382070c2c68e3b099a2c3422e8e0f026e2be459787011306056407e414f8f3a291a07ecda701f904de0908a4700ba02443d640e784960e6c38e409997ee104c54440299c1e245c6cd8da701ce05546d789c9029d001e5108029000e026450d85ad118a04da04cc007005226dc04c8a1d1546287a044c001011220720a3ca2711d6079207ec6670679026650d8a210052289c00380fd0b5a23140fb853f0e8a0f1c4bc81390c5a035c1fa88b90c8e1e3c10180990b6e1afc0af87e915be1d7c22089d1109d04de513881113160e42098c51d1441040624483ff14d103f64da897503010356189833b18e231e40388bb901a9039e6aa8da71622245c6cd815281a7289c4eb88eb1376200424e40898f3a141a003c17719620224642819d184a286c0038029144e039c69f8ba10c4631c415c833b06122e046aa8b09109a35242568a1f01c229546c98d9b00fa19f421e88d3108600bc5dc8a211c76275c4758171143a129c70f8da71b5e034c0ce80070052289c71d8089143e184c50d81771962287451180d705da2d1c06d83eb186e047c098820b1c1d034e6e78a1902fe0c9c500819b1b7636f430782a50a9a2652044c029144e001c4eb88eb144228740b880d3011228843db82830052289c4eb817711d6204450d819d01ae23144bc853f01c2184c112842b154a09844f789f5113e0e743ef837f02be164c26489b10562088437a875b01fa))) (q (q (ReplayFast.packedGroup 6 0x802072cbab043103165e88149143901ce062895b00e5031601380c500e623ac20040c5836201cc0138a1f0d4a2392039c131035e289c0398027144203145638a1c818b1954234896d0b060314316873f12f226cc3538223095608142c4870501ca2b8c32b834e840b0314255873f0d4e197439c413180e6289c0138a21035a04c451082dd00e506b650f89e10d3e1484309820b125a1d7434586550b0611a4377818f0e1e25b45a885950a621b3c36588b7024605943c7896f155504d6179813480e7289c50e80c100e6101c102407380e61e0450e4073943a030451380311962018461b8bb9034a273c11f8b811a7e289c6428a1f0aba28740608153101a002c21e88d3105e383c5108dcf184a29842bf8aaf17462f5c6c986e3029e07f40ab807d035a10440394205944e099439381c5054906c650e826514a506be5138411049905f651384c7038a05f2098c407026106b670f84a7036105660e387310605054e658815882731a0c43285451569009e013813902a626f456c867f020a03c451089790c0223ac30489d70caa1b542e381ad1442052450e41ad8b3e0a0435686c10ede14dc27c4153944204e40138a27143a052656382ce828704140788a2112f218240a48a27080e0744030867f13a612541b78371116a288c5ad83d70dd610a44d3828b040a10345b185c90b1a032c24881af02860fe20a4ca250dca22ec3c9882b060e1b6a0a1c301169d04e6013867f0bfe287a018c1c50605009e018802713f21e0450e40f589122fca013c0311442373c51380f501d204443e0802701ea1f0408880e90062289c0e880610afe34fc5108dcf186e129c2038da7027228946c9826d059220541b78371116a050c09182c48287288c39e83d7184a298423582bb174619640a18aad08d203140a440279c1e04e40138a251b26369c1098a2703a21bc42538e1f004e01842bf8d3f144230dc0918cb1040e106c20e80cb0982309453082bb174619640d68225062610f40a98b81046a253c5db80810231081e51381d1092a081c4d38197032a2322109c213155a11a41118ab30189084e0308dcf144204e45128d93144e07443788da7094e387c6588213158e2872111c9b30291084e69f8c370fee10f42bf8c25057619640d6831309fa251444d82348293052438740f5944203d410980f50062289c51089790c02088c3c782df155623c425a836f06e222d42c88a1c844728840188a2703a225e413787df0a7a147c0d780c11439084e5578a2481eb289c51089790c02101c09880f50062289c0e882c906de0dc445a8591143903d651289cb11761ff407a84a30c56080629e83b68287289c0e886f11c3e1fdc0d684fd0c8a0c4c4a288d3190e32c44d3889b04020a0c13c850d176e1e5c1908a1903fa0c9c0a14031943e00c4352821313b604ba109ca1f02ba00c451082130d0614f44fc8a21143a03040e281ae8427287c01889bd0c020574510826f0f1e276c0708979133624d41118213045214dc40e8783109d03d65108a250dca2ba445d879317d500c6510803105aa28841698a27144225e450e80c101ea03cc29e86830a3e07140d740f5944209bc3c78027106234fc0308c37143e15746428bb9034a273c11f8a1d0062383c4bc86011b9e2abc30989e105be1e642128aab1b2623c4020821f0992387c122898301ea071451340f5895e369c40a80f505a20ac40b242d5955e2892169ca1f0b0a044407486130caa27840918a1d0e9204bc06089df038e2d543918a5e8563236434841af92f21804181880b0c9e18c42214159958a071418181be82871a3c6d7817714020c3c5c281ae8273272c45d87930ecd00c650f8a2112f219541698a1d143e27843098a27080e288426182d5026204e416e8031144504e669f8061143e35542ae8bb9190a289c2038a230e7a06fc50e882f184a15fc61b8a2114c22e8c2b485730fb606944e7823f12b22c24005864511a6387c6d384a712f218046e78635128605640ee8a19064e1a3c0bb830f0cbe014c5c281430aba28844bc8d3f1b9e22ec3c98559060e28046d7813916ae2c446588469141a1c3a0a1cd93056236bc0a18a0116ae36ec6de8b1110da1f4465842dd88d224b4062870e80e703d450e403180e600c216aca1d143e278430980e9022204bc2c28123038e2b543a48acd134d0b4e51286e511761e4c3b783070bf21c3a168cc3700161914145875d13be32c40df8b81158a08d2167c6eb01820a0c0e8841f0e4618c417042c5944e074420389d3092a0dc41b782070d910ade3c08a1c85671d6c225423591a608d2158ca1f13c22db44d788c30ee20a9c3988520854f2db44d78a1f11861dc469f81fd00c230dc6128bb9143a030441789e10afe32145108cb117ae2e8c3a883af12d20af4318858505c218d207ac0f5144d09e61d183ab04f10a965668250853f260c37e40f592d207140cb8195152101ce5138197032a0cc44878bac806303045138aff080e130c136847707ae0bc417582d308d62e9c17e8331134e01cc24a844305121d2443584d9088a04a404d83e707a210340188603065a0fdc52283fd06020df407a41bf939e30dc612857f17561f62030c061037e287a0ceca1913d60672030c061053d03265108a25100e23d40c780c8837f018451389bd10220a940df85e8854b0a94513409d9732) (ReplayFast.packedGroup 6 0x1ad4400862d104e22e438f89ad152a24e20ccc69d03d6180c3e883c10a8624a439d859d074d053607980f10ba202340f586030fa225ec31d40eb944a22ec4f48a1f033210bc3c6805b178209ba004cb830ac220dc1668a25011a01fc0a6880103be174417b886110be216c42e87df15d61cec51183eb179a03ac004834d035216043f340098c5a14f410085430ca624a41bd8008835f003c01881c5080e062c13281d50f9628943c988010d39066642e8a1f00b62f041a640c3801e00c40dd8591098a07141328119032e13dc17a8a23055a030c328400f86e60dd445a800e82d728943b985e310c21ecc2ea84c9121904ee6388c25057615fc120813b062624fa09dcc7105f2309415d857f04820c2418981d2816b1a743ee8b94816729342b9405d9092177a007c00f11ae288a007c00f05da288a007c591143e036c52d82870c86184c02e828b001e190c0828113083a18b43ef8c0e801f003c5cf8a1f13c2184c1b58a2506ee0664316821f0dfa1e641a683a104de220c0b584ee80bb0dac512837506e60d8405982f7144601744cc8a21060225e445d8a2c8167036c52d82870b22287c145864306d628941bb81c505e602cc26284cd080e125c248862d137202d423b8a22816b287c09d86130dfa142c4488a7681670bcc1b0827b0b22287c321836b144a0dd41bb8373046e184c49686db13c2288c02e899906822884316897905460c043c988bb005e16dc3cd888f09e501d603a80b3016a28c20d6ca270fea17a20d1c4890829067651386b513b6201c4fc80b88337289445d8877056d01be0e384c90739019e51f80f480cb019c03281e880d300c4003403d80d201ba01dc03b007a1892072c10f186e15fc0724193918a03ea0c1c2b9061215fc120415d879a0f140ae8a2480df01bc0f4416793f221a20afc1c11265057651087930399053e63884bd0572273c1848c37184a15fc5d581b48263143469f412f85161d7412a40fd820a044407e412985160a0c443411d96e634fc0a740c5986e0312080cd5516e10356253824e819b27dc10540a582be029418740618f2e28640f28b151c5a1f5c0cd405783fa34fa018c05704ee00c202bca230016287402b8a2705da0a3451287fd0062278403080cd01aa0f2451088bb0202047434f875d0c5a04bc37e8b5c823b002c02b8a2701aa190a080c057144e2874066800b1446101c06a83d708e20bb4266848d079205e41f580cf0062184c0e88b45055e1d74316812902ce047206ac057144e28740058197032a033420383610ba6289a066c00b14460bb41468a25155e288202bc00b14460bb401886a5143a033402b88eb01aa2bfc0c188090349035601881870016033c1358b9b144623ac40886a50c260bb406a8ac7051a0b2c5128a21093e22ec39483ed0da21b62066ca230016287406788110062184c17683b3033a04040d183c902ba101c1468a251442270445d81310c5a18bc20f8193076a09fc2c386a30ade0a2c5cd84ed070a269c066839b06c20bf427d8897073d05760ae8030834b059451241a3943a06740808a230016204401886a513c20bb43188197032a059451289c10ff22884098ca25138201841d980310c26002c51182ed11760de4098897f12e624a415981390dfa064c3b083a706d906760058a23102200c417688eb01aa0a345128aaf1441054e658882f02a50406511800b05da122456d8101099a0ffc5108631032e2fa4098816506f222ec51241898b0a0af203bcb85033900c603b8a1f00622b1c50e4031943e0624018800b14460bb403b83c50dfe28720c4c1890c5a01dc00586ab0696288c1768a210dd6068c51289c103be275c45d8379026225cc4fc893d152a1c141c6875906d9068e00583c50dfe287203bc189144e1aac1d88a1f143a288c00582ed144a22f403b8369116a16420cec4a70371062650f87811439059619988bc82a7054c5eb415796121f6c6d3894303ba055c0ce41538f0232120a4c9710d0a193a039c07316ad050e55f81890d32068c0af830f04a60292091ca27010213dc0e88119002e2a42062cc250b4102de13787df11f102a62c285de80e732c45888a1d177220bc2b44027894e014a005c00b016e01cc51288071442009c0548a1d018a2ecc51289c1100e15dc45d8ac70c5a1bac39f83790f8a0f044d585f50ade063a062c34b10b102a600580b7004e02a450f40b7801601cc51080b70dca11a40c740b7944e02dc0398a2514421e4c4e588bb12f21ff406240b7944202dc0058027035902de0398a250ffa002c50f875d0d3e289c5108073144a22ec01380b717aa1ed43db862d0e7e1c142d8896d0bea0f044fe86d30f5102de0058027144201cc51288bb11521ccc1fd8061143e1d7434f86130d1610cc46c88db108208343c681230dfa260c14e8164801701cc5128027001602dc50e8781143d002e0d88073144a002c0138a1f11d6103a005c00b02862b1c50e4143801601cc018ca2514422abc3fe86550dca272c300897915d2050c3b782010699002e50e80c1006201cc6c88a250ab234fc6588061186e287c2ae8c85001610f45dc81a5139e08fc5c088d3143a03040a9850d034e35543ed82a7035e01cc0a48a1e835f387c2538073144a15640138dcf1b4e093a0a4ca21144a22ec32a80410dca1e4c4bc8307103d04c629e86830ef2)) (q (ReplayFast.packedGroup 6 0x2451340f387be06b40d240f185da288a075c9e113d1037633a8a2681b7059c513409f813e289a055ca9d0156056a064c1c5144e071c0db809f0171030e0558350816f26c4513409f93b6287a047c811144d01de4ed8076810f099412440778856165a031ca250c262784031811301e6044450a83190586122434684f480c7001c1328a2513c2024430987fd143a018c430858511c221fc06484ef14a605cc39886f480c7369c51285591b220214612808717460cec15d892b000e00c463883090c7a15fc00b8011002a13dc5fb8c37062624fc0e9831b13c202443098265038a027c05a846f045a35545dc8a1d105e058c4a087970012373c50c8327094e1ff43ef867b069209144c184a51252018c05b823b0e4232c43c08153190a015c6d78a010186005c00880150f3a252449b8e1f00ee024c27d839b084e023a061c0c3190a1c84658823b0012373c51285591b22216c1d3855703c22d7c2f285f1133e186c55f81b881870ef41f888d905b20ce42ab8e1f12c634fc0a1863501b902de53f80b6816b18c43168250813f030450e409195a2003a03acc7100e9021e51288bf0ffa021c07e8007010a000404f8a25117e1ff404380fd000e0214008801509ee0244318862d12d22872048c091009619fc58f84c9137627144e18ae3038a12cc4f18a76813f289c4dd8a790fbe027c2788a20813f012c2b6876e812303f451284ef10ba0d340ec8be3020623fc47e84ec810f289445f80070ffa021400080e901e614e40438a270122001c04281f70f022872048ca1f012207dc3ef8265143a03045bf800f0c62012c45c84ef0eaa16f43a785c110be027c2a280b5053e0dea05aca250ffa13bc51380c104ca2dfc318800f001222bc05a82450df902d651287fd074e27ec4b8814914060a443dc86df12260a6204fc6770ab6091411783a68123004400a84f7002e2fda043c007010a27e44f789f5010e00045128a4b0a7203cc07488bf0ffa1f7c070876f04c2012c45c854509de1d3c2e08a1d074e156c434822f0271021e50f878114390216008801500de289c27b8017030e232413181c5144a001c0188a69165a117c0428a230a9e0a6c04387350516124451287fd14421e4c0d080a305c60d345828996810f289c0c38969143901be003818700de164450e408591762882037ca1f143a27e44ed806f144a2b64060825702b21f92037c06f14d227e400b8015030e00440008a1d144603041d289df00ce056450f828b086a02442c3876e80df02d46e789f904ea00c463880851c1e061c6588ad900220054478841b010e027c51f8a211c3e129c51183530186287c64289db01b628745dc80c104e621a44ef84b9051212f44e7815900de0a2c51882ef05720c2416b876d118e221c21a8395158a2e040b683a90b5234fc3b98d5502ad036e4fc8a1f13b6061c13583d102b60e740e386411439030e0c38591143902d651183c5002e004419980cf17de0ee2042c40908e901360068015150100d61cb8035009a230203dc94b0dc101d65b6821700ad012e2e185c511710116110805b143d010e36a87df04de18245194009943a0024003400f85161cac1d740098012003c0e2826501b60634510804312f201d43c9804b00f6288c1f588bb008a01ec510800912f201d43c980db117602d42648889031a2aac2fe80c30699011650385cf172a1d341808045144610441868489063e287c55b87fd085e0d3407c82950fce018c3c54045810a132418f84b111e2106c4f187af008a082450f826f156e184c064c16f143e1ff42c28aa88187010c0e280a305160ebc12d871510ad02d600788911442226400480750f2625e406d88bb0096063402181c5095e12c4478841b13c61ebc0228a1f156e0e84051c68302820d22042ca2112f22aac0f185fd06a901ee52b8a2280eb289452b8a228097288402580091376288c52b80c909e222840b088dc8097200400489bb144225e413280db009623ac0ae404b94421e4c4bc80b4808b06ec08c40438c6218b4321400994460fac06d800f00620714004807b04ca012c3d883b907960efc2628085141e010c09284070f9205e403a80448013003c51182ed179a0efc01881c5080e062c1f580db00120ebc13e86430c62030c50f89db156e1f2418b84c501d60a5433f860705ca04dc051812101de09a408d835b013621ac0d481ab13420ce2075c00f144628841768bcd07ba00c40e284070316295c512880101b600241d78643032e06540618a1f13b62adc13280eb10c21614449879d01e2264c3dd82bc81e3289443089e90bc215842ea807f11c503ae00780c3143e00c40c680db156e00243218631075e09f41448a2314ae0bb45e680eb077e28841ee81c5080e062c512880107d61f2418b8265025210d40bc809b073201d45e281f10ac222d40a8808d055a251c0c240eb944a288417681c5080e062c4ed89930d72268435b818f01d62c4c309826f0eee1e143b584a481d728841ee8a2505da101c2448be90f260d52004ca21001e071420380091446295c18f8a248013003c01881c5080e062c0618a1f0d6a276c06d818d156e131413281af0c5a00240758a57144503ae0618a1f001e00c40e284070316276c35a89e9035e18b406d8ab7098a0994512880103be288c17689f901d603c4079853d029a066429e8683143e) (ReplayFast.packedGroup 6 0x53470740ab944a045405581f715f905e60bc892c835f2e1434c825d01d103f611681550eea14345318ac480b7287c49681988033271c00c807309d606f45108d6b1ad21fc4337800701fa0b343f7897915ca016a0d5cd55128106a61758084834b214c0aa41a18cb2273c15d8bb704e630920becc37184a053c01b894082c713244428aaa823b31c410c87db023a097c0be402790f21f5c01380e8817f2afc02940af817e284203acc71049601d2034c06918e2058a014cc71015e00a43ed826700ad044e08985fd008506760e480948337321450f8c37047e0f5434982408333288445d879312f20cbc183870e831b131c281418b8ab22e720c2c50d034d060650f826113fe18420b5cd6b0f7a05aa07ec9c700320f8206acda70f2d020e7078a19062a387c70784a701f901863cb80d514322db433689c7003201840418e0e82fb250c0ee41699b26369c0aa4163984a0cec189824a82bf31c458e84eb0d29056e132815e82771fb40018b6e813f07540458271038e29cc04f80b8817b15cc2bf8b74810706f4467405194460d1402882c080f328745dc882f006d016e4f982fe807f072c03c80bd0106131c02d803e81fb1a3c11980e8806b00d41c940c7818e0054282404d80260132074c16302b605a206cc0d90d9a289a04ec09d144d00be316802e815703a407e4071827602ac513402980e200a20afc03102bd002e005817c82f31044005824c82ef002c39340df8386037a0b9c03114f905be0188c710c460ae20b6cc2501c900a661b85250051058e0b1830e82cf22d453640318062001a0b1c2fb0016197a03fc07f144d01de03b8a2682c3276c51340d580160352030c00b00c1048e005812282bb002c0fc415b801605da0abc211144d047e08f8a2682a727e4513414d801611fa0a4c3cf144d050e00584b082830a14513413f9682289a09dcb29144d04e65778a26826f002c54840e181c2289a097c37f144d04ae0058a3c824f20745134125876a289a090c00b0d8d046e4438a26822310d4513410d8856289a083c00b0965040e4798a2681f31adc51340ed8d72289a069c6bf144d030e4038a26816723ac51340b1936a289a052c9f5144d024e4f78a2681231af4513407f8016034a031cda70ab22d9a005ca1d000e0634005405b81860e5a023c829131e02545bc81ce801f0c0429f86248017001c0058a2500e6022c2638047143e038430981c50012099453e8a0f00c601ac3018a1d01822adc05a83b50832016c1398969032e06545108331031e1c3c29b820111be003c00282150ffe0d1428b80fa80c728740058a2500e6001c53e86030116131c5078265038a011c50f861311d6276c50a80e101822adc05a83b5001e1a0c1a485450e1e288202dc8eb1022287c4ed86b50696148459389f9019a1cdc3868703136a260c4a4837b176208ac456400f943e184c02d80430b0a105a005c00700161954510400b808e287c0708a1d0c26071413280c1025e0ed40078261001604fc0a2400b808e287c0708009143a184c0e28265018204bc1da800b13522882007c8bb1441002e0498047143e002c132861313b623ac50a8073038a27bc4fa899f01221524443850b143a026c3ef80c112d202d43bb8349130601fc0238a1f0122267c0058a23038a099450e80c1016a184c4ed850b11d61ddc50a807313760384000841b05d61d0c00784a500c610a43be400f84ca071406080b513f2267c0078781086a287c2c2858701f2220203fc07f1176288203fc197008e002c50e80c104ca287c30989db11d628540e28801024e22d4282807f094207bc0f5870300b6180c1d38545123e2ac2049c0470462287a03dc201008500d60358034808f001c0048a1d008e2894400878113f22bd40cd8a20808f288c50e8107098e01cc0e2807b07e2001c132811911562f7c20d809305d60afc023407b902228740048a21000e1e044fc834b0b1101ce01880068017288c69f8009082201ec5108b0b186e001c0058c7104360be41798af3184a0aec32c83090c8a122405888f50f6e1ed4130827f177e0b0c56d86491aaa099414287931176156470784191376373c0e2857f1002369c08684e30066111c6c8813b0916234c5848ba3045a0c4c4f5893f020608740f980ed02d62ea43cb807303f6235422440739432321c47680b30fb62db46d78a0110f2014c0528e310302186c4c080730be1043650f8a1d0856161c0608ab70865040e3018aaa816301ec1798009038a13143bd8a21000e002c214828504ca07aa03dc009144222ec4008793020621642d983fb0b6221dc05888470d7601ec2ed410394421e4c0038285137622ec50e80c10062099440083af140e25e43d08845021a042c51184890f160a545ef8bd0816327e439785b10b6602c207cc7df04c215141a440cb84aa269c0ca80ca81e71d1428840f18872289a067c57f186e30940678cb10b5a28745dc8ba3105e058a067cc251772039203ac7db00e902c64dd890080df217405888b3074d00e607980f1000e061c53681c103860bdc0048a27150e287c4ed80cf168204ac05c87e500de28945ff808b00722082079c0091022289a01cc03904ca0f142f58a1681e328740788009144d03c600480f1033a2a8c50f40f1800e28940788a57144503c64fc80f901e2001c1c881c7144620a407940f99022)))) (q (q (ReplayFast.packedGroup 6 0xe62e68a208017280402a8dbb0cf236f2004c0d5144201fc020803f0caa25b4004808d00c2063c29b805b12f218b40e38a2500f202ec06580e7019a132402984410015002601c803f00c20104510818f0012017c02888bb116202f404080ab108e033a004ca21007e018400485b30e1d002600380bf04e2288406c805b144a018401f8a1d0072071c02080790012076c069819f0a8d02fe0208a2100c200fc0c7803903fe165202bc05700aa17c4243861b017e03a2017cb571b26015c5b9807d00aa083c017400980120e0a03fc00900fd027e004809e80e300240384077801201da07bc009035903ce004816081e300240948a2681b7002406d409d80120272073c00901cd026600480988173002405c40ef8012051a076c00902ad03ae004811e81c300240a940dd8012052206cc00902810356004839081a7002406c40d180122272067c0090939032e0048a48818f002452040c3801204fa05ec0090271029e00480a6816f002407040b3801228aa058c009025d02b600480dc8157002409340a980120492052c0090fc9028e004811a812f00242788a26812700242368a2681230024088408f80120432046c00901e10206004810280f300240474073801203e2037c00907a5018e00480ec80c30024069405f8012030a02ec009016d016e00480b280a700240584051801228e2027c0090b3d011e00480a4808b002404940418012182a01fc009012100d63ed8b091b4e0474019cda7006d00be19381ae80331a8450d400994420024003802f00321e0450e40198012001c13281c504aa0a2c03985e7007e02d44bc8251032a065c00c8a2511761e4c05187fd0e16287c4f080330c2625e451288bb0f26028c3fe8007011a219c27789c5069a26e41a3898500dd00ce01a8041069a2ba426489c503d601ac1d08603143a2b8c15a80330c9e001414b4041820a044a00cc03f12f200240038265038a01cc0b98b83003204dc198860302ba00cc47882de805f00bc003403f801207141398a1c806b01cc0f7856102c500ce50f89e10c2625e41008043008a02a2017c0c1143900660398265038a2e0c09081f5134e032c0ca841b026d002e27f88b90c06189a004ca1d00161cd4390800704ca03440e2800913ee27cc510807300322b1c2c8819712f2048c53f8a250e161ff4017401980161cd4390800704ca03440e2800913ee27cc5108073003225e453f803300161c8439a8a2112f229fc50f8731000e09940e280730ffa052c4f08a2511e210440b98b8302e2180c4f487d0806700cc00c800b0e421cd4510897914fe287c398800704ca03440e28073098e022c0b98b830c0603cc1fb830101ee1894077800501d61f42019ca250e1600be45d81e715d213bc264808d03d6180c57580f307ee1a143408ae308820c041b180ff0f7e04b200cc92d0016287c003872b0e6210cc04d80190332289200cc1c500e6131c0458787144606a40ce400b800e2884039800b003228942638455038a03440eb81870f8e0a2c0198a1f143a00d450e800b001201cc00c8a25000e022c0198a1f01a2061c3e381d708aa09c451088130296106c3098a23005e011c35881b30212076c07d8594806b288c41483310256278413f80c7007e026c4b386550f6e0602019c007158e2872017c07308aa20a419884c7008e2de404d814313c627c200cc007143a002c563805a8017010400c8a1f033200240178a21006a162446d8019143e1d7403981c5000e18b4132804112f22894263808b170607ac301803300e628843168979000e00d41328a25098e071404581eb0c0603cc50e802f031a00245108589144612240038a250116131c1f880d100160dbc1b888b5026a296c2ca896701f6042c0284033865e184c4f08033031e0b1c29b874b0b2a193c39d87470dba2b8c330870d00ba254201aca210082006450f85b3006500be003800900e61ff4512808b098e2b5c40a8a21005e16cc3db822704ca07142ca83dd01a200d2017c7fd144a203c40a8019143e010401788f102ed006650e800700320204027403783ba13443cb4033865e1c3a00ccbb9000e20bc0198a25003215fc612810f001201cc6388a211446017c61b8bab127e22ec00380bd019e00dc643859517461d740d98712803300240398c71184a0aec15c863d1a7e2ee408783090c8a28945108a2300be053c4698c371aaa25e445d8793060e15643858d91000e20bc01980410c5a15fc6e781ab030a369c0c58a19064e129c066870f033217dc64380f31746148c0fe8063090e03a40298879157e383c30d84c50be200645ab4041801201cc6388c2505760ae431e857f000e34fc5108dcf102628745dc882f021e288c6aa83090c8a24b40208e1f00c224b450e827f009e001a030ca251b22156445d805f015630dc0a78ba311a605f403c81a70fb609946d38060809f04640088122808316c4510881314461224208892d09c606f44bc862d008205e451288bb0f26017c02780970eba1acc28780a308ce1b540568106812f2884004881302f2289445d80ab174615fc6128bb9021e01cc63885b11446017c61b8bab127e0aec15c863d1a7e0c24322814f11a616542ac8d91094e24b427181bd006635540038a1d105e373c64380bd0356061412180d503fa286419382650506025c0b58b57150a121c074805310f2) (q (ReplayFast.packedGroup 6 0x942278056805300942448604802f1eb41238a8104e609fc318800f03421db411f8b8111a600a40038d3f190a0024658803118e2364c14985e3001a12a41508da7020a000c3cb8869186e086c21e88d3158a06146e78a19064e2ee40628b111a7e00346e78da71b26129c00b4029816e25e45b0818f000618d43ff822d00fe134c5118d550f2e2b143ed8a1902760c9c014403f806231c46428a4c806f02dc4bc83e304c100d600382650382065412840179aaa005a015cda700be0b0c23940298b6a1ffc3ef864f124e383c0134025806231c461b821b087a234c6d38c850afe309415d82410eda2c240d28dcf177203140b68bab006a25e45b08a19000618d4193805e802325e45b080110ffe09bc38e80250401008603c8a1f01e6061c0618085017100060008a1f0c2603aa008c00700f2287c07980b712f202e40c7888d01ba02c410187df009500360048013001a00440218a22801b001c0028345144a00240098019143e00ac0068021000e030450f8265032e2e6c51183eb005100ae00383c50116030412383331452037c08b83b88053001c048809b015d009603c8a1f01e6241c490804e8043001c0e3806f02cd00660038a2105e6030403c8265143e03cc012801905da288a00cc007006228940458005068a0994060802101fe00ac180838f07b60f445108009196234fc63880db186e086c21e82f905e620d411f8b8111a6364c6d38019026205546e78c85143e288c6aa82eb0fb628a43d6803304fa0a24056827314320c9c3188a4d12f21ffc5b084d30fda000c5888b5700be114402b402581a2032405c825505160a1c01282ed144500962ca88b111b6236448e808f027a04cc053834900ba014c2204021800e28840028009196234fc0188c7101b630dc10d843d05f20bcc41a823f1702234c6c98da7003204c40aa8dcf018209942bf8c85143e2ee40108c25018a25e429f8bab144635543ff82f105d600d426987ad14320c9c58880b516c21fb40018b57094e015a010c0070012061c139804d038200745114019800e0bcc0188c710afe321450f80210012036c6588c37106a1db410c8ac509a61e3c38e80188043001c060807904ca287c06880c904aa0a1c179802105da288a010cc37143e01e407980b900e60344658803118e215fc41a82190032035c04e401d800e06a404a40158e1e184c0544005800e271c00e8d3f144200c4512808b1b2601e46388a1f01e632146d38775004a01846e780091962001414781c1032a056c0b780871c1e1cb461b80b9087a018c0c788350eda08fc5c088d301fa27ac5118d5516122ea43cb8a1901ee247407780370a6e1dbc4bc80290fb62d8409d4005800e00743ba8da71b2634fc4e3802500c200540c38c25032230dc0048cb1000a00c463882f90576066c5c0807f0f2e008410d843d0dae08b46e78a19064e00dc31880c100f209946aa87db16da36bc50080290192010412a40299c1e009a00ac007144200743ba802500c200246588dcf1b4e271c69f80311b2620bc03c8c71143e03cc6428029004a01ec0038067002a091c0008a21003a009400480050062289404580c100f2099450f80f3019202e423d89790efa158403186030ede080411e803e8053383c06480b902de021c03980630e5a30dc0c7843d106a1db411f8b8111a603f44f58d5516122ea43cb8a19123a02745dc8ba30032009c0148b6680ff2ea46aa8b0880f7001c51280790062027a00ac007144a00c426b8067144200240608079143e005413f81c30c6609640388041123a1dba038c0b7031d019e510802504f601e450f80f30172023c3cd80aa80c301e4064800701820994004801304a2065c0218a22804b009403080e1000e0304132801304a2065c0218a2280c3001c00e8d3f0eea00946d389c71b2603040188c7104ca373c00480db015a32c412a816f04e630dc318872d087a068411f8037170216a428681850f2e286419380411c1e009c50081ed1b5d010e0038a2505da0592020c007144225e4002801d006228940458265143e1df42b08603040208f401fca1f01e60624021402581c2001c060803f032e21a450f8265173609ec0e38a21144a00940038829144500964bc80b7004a373c450888b05b616d43c482610b0e10ca012c01d0eea369c6588005006231c461b82f9184a0aec0cd8b811a7e364c64286590eda00dc2868797043610f446980fd038607044e38a2314321634193805f08ee00946aa87da807f070c0e0803f0b1a288a01fc01d0eea28840038da7196200c4434800518e230dc17c87ad144a021461282bb03362e0469f8d93003a321432c876d006e14343cb821b087a234c07e81c1038e022c01f8007144a0aac1e28333014201c44d282a8807f373c01f8a19064e01040038a1f138e017c4bc81c30382071c0028031011609940798a231aaa03d43ed863116da36bc50080271c1e135c214809903d224944f4807a807f00746d38005006231c461b82f9184a0aec0cd8b81190a19643b680370a1a1e5c10d843d11a603f44e38dcf14320c9c5118d550fb62db46d78a01004e06bc707803f1c3d017e70f8101035d01065478413010500fe1ff8672802f2d5c02b4013800e004c00b81c102cd00de0048cb100d100967078d931b4e00dc5b68a191b5e0c9c04180270346019c50080250ee9) (ReplayFast.packedGroup 5 0xf545c08a23003a309405b82bb04821db45628d551282369c5108d3f0fb600cc005827b032e2e6c008400b806200045318c8518e230dc17c83d5170218a418d857f184a0aec120876d158a16a46c9894102d20c540e0801f0086373c50c802717722eac0628075162236bc0054011802a287a007c007000209940188a25011601ac0e080790192002411c800f008e011400881c3002e03d45114017800e00041328031011601ac11c80790192287c05b80f3038e279c022804700da05440e188b5086225f422984571442161c0c78007144203041328a1f01460264511875b1246017416186c30de6291a008c007190a00c4638800114c618a40028c3705f20f546588b8106360994512808b00d601e4036803d00ca05440bd82390382071c6c98023003603042bf8a1f01e6387c05180f100b61d6c5cd87eb1772013c0cb8c2501ca2eac0df805d0b52057c0bf8a231aaa288469f885300861f4c0b48dcf005d003e00381c3038e0304205819701e211ea006ca2100a21e4c5e84005800e03040c8828708f5000e45080028003288400287b7143e1ed4047800100f203cc05240058002287c51088bb0caa02cc0a2808e8007014403c8a1f018e038c03b4001800e03041328a250116288400283450326001c0048005068a288451280c104ca287c01a8001032e09445cd81c70006161c0484003943e000c05b818e8007001c060827b000e099450f800f006d00060038009196234fc0188c7110d230dc10d843d05f200346e78da7000a0d145108d93144a03041328c85143e005c0038009196234fc0188c7110d230dc10d843d001a373c00c8da7000a0d145108d93144a0304132857f190a287c0108c25057609040c1876d1702234c0078001020a0a4c25480030bc609a456282a1030a1e5c50c83270022024c511805900e200ac2ba80388023001c06080190042309469f8c85001232c40188c711b260a4c2f1800d10d230dc00282bb03062e0425482a11b4e04140018797043610f4469857f04821db456281851b9e28641938269068a2894045826501fe00ec016802b144500065118007018200040148007018200c40048869003200840008cb11a7e31c461b8c250576060c5c0800d1442364c6aa802509120b0c2098be9148e287c5b080110112018c03840299aaa001c5108031144a022c002834504ca030407f8019004200244348cb1186e31c461282bb03062e0469f8d93001a0e3c1e88029000e30dc0048cb1190a01a469f803118e2309415d8183170214346d3897916c2000c3cb821b087a234c0aa8dcf14320c9c31a8a4d04ca00ec2798b1d00922c441b38b5706ca))) (q (q (ReplayFast.packedGroup 3 0x63c00a8d9309ae133c004825504fa0a2426a83591c1e34fc6428c7114c618a4658843d02de0f545c088d3050e14340b489eb001e001c0608005143e0044264807902b2029a007c00f16da01f450c802700aa00fc58885ee802b001c0458a2104ca22ec1c58a210fba1552008c005099201e450f80f300b6013a007cc85006231c461282bb0cb21db45628d550fb5002e50f80f300f2001426481c700b6013a002c007000a03645104005800e001400080790062099450f80f300d6071c0524005800e00246588c85006231c40008a63018201e4132857f143e28946c9808b00d607040e1800f1c1e00140648c3705f2) (ReplayFast.packedGroup 2 0x10c511400f800e03040048013002a0bcc0b28a22801b288403c8a1f01e600343db87b5011e003c0528a24801b28840078a251176000414a807912f20032007c00700120304132800b04aa0a1c65880310002298c6388c85001e2b1441a876c801f001c0608001000a00c400582651442287c008807300c6)) (q (ReplayFast.packedGroup 1 0x243c08a1c800328740068dcf00020a540028a21144a22ec03c809701da25e43c98175060e000a002c0070012002c0068dcf14da065c0098005001e) (ReplayFast.packedGroup 0 0x70002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a0088040000000a0004000000004000800004010000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a0088040000000a0004000000004000800004010000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a0088040000000a0004000000004000800004010000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 76, 86, 107, 122, 158, 173, 175, 206, 215, 219, 229, 231, 234] 0x4a0088040000000a0004000000004000800004010000820000000000000 hsat ?_ (by rfl)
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
