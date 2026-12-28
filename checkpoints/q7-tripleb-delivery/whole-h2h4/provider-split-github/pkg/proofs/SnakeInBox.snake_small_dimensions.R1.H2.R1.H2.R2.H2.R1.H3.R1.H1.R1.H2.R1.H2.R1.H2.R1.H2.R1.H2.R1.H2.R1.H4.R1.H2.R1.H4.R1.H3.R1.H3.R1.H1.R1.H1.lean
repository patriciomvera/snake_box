import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1686c929a)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xba16c2681d) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1a224447889) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1a23346288d)) (.fork (leaf 0xde1ac3384f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x101147) (leaf 0x1da3ac6686d)) (.fork (leaf 0x15e2b45588b) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x19631461883)) (.fork (leaf 0x1ce1dc37867) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ba2f44e895) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1e635469893)) (.fork (leaf 0xfa1ec3985b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1622bc54831) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x17e6f52a6)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe619431823) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21d439865) (leaf 0xced96242))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1f63d479873)) (.fork (leaf 0x17e2c4578a7) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b232463889)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1be35c69897)) (.fork (leaf 0x19224444809) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 52 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 58 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1508f0)) (leaf 0x1722d44c839)) (.fork (leaf 0xfe17c2781f) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba3546689d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1de344678c7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xc758723e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de3ac678af)) (.fork (leaf 0x15a2ac5288d) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1ca33462845)) (.fork (leaf 0xf21a433849) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1c22844e821) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x12789e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e2d459833) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x18bf102ae)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e63ac71863)) (.fork (leaf 0x1b62744d88b) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1a233c48851)) (.fork (leaf 0x1ee1dc39837) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1e638c59873)) (.fork (leaf 0x17e2bc4782f) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d636c668cb)) (.fork (leaf 0xda1ac2682d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2744688b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x7)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x16c6d129c)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1ba1742a81d) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x12e25449883) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ba3344684d)) (.fork (leaf 0xfe1bc3382f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1762bc558a3) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21a433865) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1822c456831) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1857032aa)) (leaf 0x1822f45689d)) (.fork (leaf 0xe61ac31823) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b22644a889) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e2344678cd)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xd259d338))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1622bc4782f) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61ac2582b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x15623c45883) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 53 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1776e75cc)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xe619c32863) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2744c895) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be33c6388f)) (.fork (leaf 0x1e61dc39863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023c4778b1)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d21e434865) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d239464869)) (.fork (leaf 0x16a2a4528a3) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b235c698c7)) (.fork (leaf 0x12622c41803) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1762dc59893) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2bd)) (leaf 0x118a2f)) (.fork (leaf 0xde1a433847) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13a26c4a88d) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021e43b859) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1d633c6584b)) (.fork (leaf 0x10a16d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1722a452889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b235c4c859)) (.fork (leaf 0x15e2444788b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x73066)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(start h 6 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1696cb594)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc21742a84d) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16228448889) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1da3446688d)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1da3345686d)) (.fork (leaf 0x1d62b4558a3) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ea3945a875)) (.fork (leaf 0x1822c4568a9) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x181efc2a8)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1c61ac33863) (leaf 0x20230440841))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1722644b889) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xea1cc32855) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1f63dc798e3)) (.fork (leaf 0x17e2c45788f) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d232462889)) (.fork (leaf 0x1d61ac3184b) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1de3ac7186b)) (.fork (leaf 0x15e2a4538a3) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ee35c63897)) (.fork (leaf 0x11e23445883) (leaf 0x129822))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 52 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x151872)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1021842e821) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x103133) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16a2744a893) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1de3446784f)) (.fork (leaf 0xea1cc29833) (leaf 0x120810))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1de39c678af)) (.fork (leaf 0x1da2c4568a5) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x19e324638c3)) (.fork (leaf 0x1d21a433829) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23a4738a9)) (.fork (leaf 0x15629c51883) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x2b5)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1d239462865)) (.fork (leaf 0x1422744d895) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c234466891)) (.fork (leaf 0x104177) (leaf 0x124818))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1d633c658c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1622a453889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19a2b44888d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x5b036)) (.fork (leaf 0x1ee2e45b837) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(bitC h 24 0 1 (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(start h 2 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x16f6d729e)) (leaf 0x1822e45a839)) (.fork (leaf 0xfe17c2d84f) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16625c49883) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1de1bc2782f) (leaf 0x11f80e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1de3ac738af)) (.fork (leaf 0x1d62bc5588b) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21a433865) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1822844e891) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1f61ec3985b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1887092ac)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xda1a432845) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e639c718c3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1e2344678c9)) (.fork (leaf 0xf21dc33837) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1f63cc69873)) (.fork (leaf 0x15e2ac4782f) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x19e3346588b)) (.fork (leaf 0xfa1b435865) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x13a2444688b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e2e45b897) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(inc h 54 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 61 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17aeee2a4)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xd619431843) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2023846e8d9)) (.fork (leaf 0x1aa2d44a815) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de37c6788f)) (.fork (leaf 0x1e61ec39833) (leaf 0x121892))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d61ec3686b) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x18624c41803) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2023045c8a1)) (.fork (leaf 0x1ce1dc34867) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13a26c4681d) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021e434859) (leaf 0x12589a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1e22c4578ad) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x19a32c6288d)) (.fork (leaf 0xe21bc3384f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1d22e454889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f63746d85b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12c828))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x640a813024043084)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x168eca592)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xfa1742d81d) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16224446889) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ba3446688d)) (.fork (leaf 0x1de1bc35867) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x107147) (leaf 0x1da394668ad)) (.fork (leaf 0x15e2b45582b) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1c631461883)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee39c53867)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1ec3585b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1e22c457891) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1548f8)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xd619c31843) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ce394718a3)) (.fork (leaf 0x13225c4a889) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1d439865) (leaf 0x122814))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1de2c4578a7) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a232462889)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1be35c63897)) (.fork (leaf 0x19226444809) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 52 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1736df2a0)) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1021842f859) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16a2644a893) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de37c688cf)) (.fork (leaf 0x1e61ec3a873) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17a2b45588d) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x10f1c5)) (.fork (leaf 0x1d21e434867) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x10613d) (leaf 0x1e23a473869)) (.fork (leaf 0x16629451883) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x104a07) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1762d459893) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x18ff1862e)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1da3a472865)) (.fork (leaf 0x1b62ec4d893) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ee1dc33837) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1d63346588b)) (.fork (leaf 0xe21b43282d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1101a7) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1c23646b899)) (.fork (leaf 0x15a2744888d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x5702e)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 55 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x14f86e)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xc217c2d81f) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a625449883) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1de1bc3382f) (leaf 0xc4581300))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1762bc5588b) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ca354628c3)) (.fork (leaf 0xd219c32849) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1c22844e899) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea354698c5)) (.fork (leaf 0xf61cc3583b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1622b448831) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x15687c)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ca19431845) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d639c718c3)) (.fork (leaf 0x1b22844c889) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1a233c66851)) (.fork (leaf 0xf21dc39867) (leaf 0x123816))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f63cc71873)) (.fork (leaf 0x15e2ac5388f) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21b435865) (leaf 0x11a804))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f63ac7186b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19626c45883) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1528f4)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xce19431823) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1be35c6785f)) (.fork (leaf 0x1aa2d44e895) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1de33c6384f)) (.fork (leaf 0x1e61ec39863) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d21a432829) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1de3b4758e3)) (.fork (leaf 0x16a2b4528a3) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x18622c41803) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1e62dc598a3) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x63e)) (leaf 0x2023045f8b1)) (.fork (leaf 0xee1a433847) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13a26c4a81d) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ae35469893)) (.fork (leaf 0x1021e43a859) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1822c4578ad) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1d636c6588b)) (.fork (leaf 0xe21bc3584f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1722c454889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23646a899)) (.fork (leaf 0x19e2bc4888f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x610a212422843084)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(finish h)⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14e8ec)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xba1542681d) (leaf 0x19222424809))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1a22c448889) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1da3346284d)) (.fork (leaf 0x1de1bc3582f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1d62ec568ab) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1aa324628c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e635c69853)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12681c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1622b454831) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1558fa)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xe619c31823) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d6394718a3)) (.fork (leaf 0x1422644a889) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1d432855) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1f63dc79873)) (.fork (leaf 0x17e2c45782f) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d234464889)) (.fork (leaf 0x1d61ec3584b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19623445883) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x110a1f)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x14a864)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x176ee65ca)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de33c6588f)) (.fork (leaf 0x1e61d439833) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x15a2944682d) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ae33c648c7)) (.fork (leaf 0xf21a432849) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1d239c64869)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021fc3785f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xba15422815) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1e62d459833) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2b9)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1ce1a433863) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ca31452865)) (.fork (leaf 0x17a2844e89b) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a233448851)) (.fork (leaf 0x1021e43b875) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1b42682d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1d22a453889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2744680d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x6b056)) (.fork (leaf 0x17e2dc53897) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 89 [90, 121, 25] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(start h 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1706d929e)) (leaf 0x1722d454839)) (.fork (leaf 0xfe17c2d81f) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c23746689d)) (.fork (leaf 0x1a626c49883) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021c437869) (leaf 0xc658523e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1d62ec558a3) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ca354668c5)) (.fork (leaf 0xe21a433829) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1d239c728a9)) (.fork (leaf 0x14227448821) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235462855)) (.fork (leaf 0x1f61ec3585b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16e2d459893) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x15787e)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ca1b434865) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1b62744d893) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x14a19414825) (leaf 0x1c234467891)) (.fork (leaf 0xfe1dc39837) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1e638c698b3)) (.fork (leaf 0x15e29c4782f) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63ac6586b)) (.fork (leaf 0x16e2bc53827) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19a2444688b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x5)) (.fork (leaf 0x17e2e45b837) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(inc h 54 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 50, 82] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1538f6)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1c61ac32863) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae2644b893) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61cc29833) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f63d4798e3)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19231c62889)) (.fork (leaf 0x1d61b43582b) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ee3646b897)) (.fork (leaf 0x13224444809) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1722d4598a5) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x17a2844e88d) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1b635469893)) (.fork (leaf 0x1021e42c839) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822c4578a9) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ba344668c5)) (.fork (leaf 0xe21bc2782f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15e2b4558a3) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1be36c4d85b)) (.fork (leaf 0x14224447889) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x168eca29a)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1ba1742d84d) (leaf 0x14620c11803))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f636c6585b)) (.fork (leaf 0x14224446889) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1da374688cd)) (.fork (leaf 0xde1ac3382f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x104147) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1d62bc568ab) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1a631461883)) (.fork (leaf 0x1ce1dc33827) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ba2744a81d) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1ec3983b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1822c457891) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x154878)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe61ac33863) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21d439855) (leaf 0xcf597242))) (.fork (.fork (leaf 0x10314b) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1622bc5388f) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d232463889)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16a2b452825) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ae34c63897)) (.fork (leaf 0x15226444809) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1f63cc758db)) (.fork (leaf 0x1722d452895) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 52 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x172ede2a0)) (leaf 0x1f22e45a839)) (.fork (leaf 0x10aa13) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ba3546685d)) (.fork (leaf 0x13a2644a893) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e61dc3a873) (leaf 0xc758730c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1de3ac6786f)) (.fork (leaf 0x15a2ac5282d) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xf21a433829) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1e23a4738a9)) (.fork (leaf 0x14e29451883) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x102a03) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762d4598a3) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x18c7112ae)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da39471865)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1dc33837) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1e634c59873)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b63346588b)) (.fork (leaf 0xe21b43284d) (leaf 0x11b806))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19a2b44688b) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x87)) (.fork (leaf 0x1722dc53837) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 55 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x16ced229c)) (leaf 0x1f22e45b899)) (.fork (leaf 0xc217c2d84f) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13625449883) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xde19c2782f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1e23bc678af)) (.fork (leaf 0x1d62bc558a3) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1ca334628c3)) (.fork (leaf 0xf21a433865) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1822844e899) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xf61cc3585b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1e22c456891) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x185703604)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ca1d432863) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1722844c889) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a233c66891)) (.fork (leaf 0x102175) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1de2c45782f) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x19e334658c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x15626c45883) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 53 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(prev h 60 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x152874)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xce19431843) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1de33c6388f)) (.fork (leaf 0x1e61dc39833) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023c4748b1)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d21a432849) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d239454869)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b235c69897)) (.fork (leaf 0x14622c41803) (leaf 0x128820))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2bf)) (leaf 0x2023045f8b9)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ba2744d895) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021e43a869) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1622bc568a9) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21bc35867) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1d22a452889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c23646a899)) (.fork (leaf 0x19e2444788b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x2102202402803004)) (.fork (leaf 0x16e29c4b837) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(start h 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14e86c)) (leaf 0x1722dc5a839)) (.fork (leaf 0xfa1742a84d) (leaf 0x15222414809))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1c23746d89d)) (.fork (leaf 0x1a228448889) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3446684d)) (.fork (leaf 0xde1ac2782f) (leaf 0x11e88c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1762b45588b) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19a324628c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1ec3985b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ea3545a875)) (.fork (leaf 0x1e22c4568a9) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x15587a)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xe619c31843) (leaf 0xda19426845))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d6394718c3)) (.fork (leaf 0x1b22644b889) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21d432855) (leaf 0xd159b244))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1de2fc588af) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b234464889)) (.fork (leaf 0x1d61ac3182b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f63bc758ab)) (.fork (leaf 0x16e2a4538a3) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x13623445883) (leaf 0x1298a2))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 53 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x176ee62a2)) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1021842c851) (leaf 0xda19416825))) (.fork (.fork (leaf 0x108133) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1aa2744a893) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x19e32c6388f)) (.fork (leaf 0x1e61d439853) (leaf 0x120890))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1da2b45288d) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21c434865) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f23a473869)) (.fork (leaf 0x16629c51883) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021fc3b85f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1e62d459893) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2b7)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ea39462865)) (.fork (leaf 0x1422744d88d) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e234466891)) (.fork (leaf 0x106a0b) (leaf 0x124898))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1d636c678cb)) (.fork (leaf 0xda1942682d) (leaf 0xb956b236))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1722a453889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12b826))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x6a054)) (.fork (leaf 0x17e2dc59897) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(start h 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x16fed829e)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xbe16c2781f) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c23746a89d)) (.fork (leaf 0x16626c49883) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x108a0f) (leaf 0x11f88e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1d62bc5582b) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1ca354648c5)) (.fork (leaf 0xe21a433849) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1c22844e891) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235462895)) (.fork (leaf 0xf61ac2d83b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x188f0a2ac)) (leaf 0x17a2d44e83d)) (.fork (leaf 0xda1a432825) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e639c718a3)) (.fork (leaf 0x1762744d893) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1dc39867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f63cc59873)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19e3346584b)) (.fork (leaf 0xda1ac3284d) (leaf 0xb5563234))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15a2444688b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x2023e470881)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(inc h 54 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 61 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x153876)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xd619431823) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x202384688a1)) (.fork (leaf 0x16e2644b893) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61cc31833) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee3d479873)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae33c63847)) (.fork (leaf 0x1d61b43584b) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16a2b4548a5) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1b235c63897)) (.fork (leaf 0x18628c41803) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1e62ec59893) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x202304588a1)) (.fork (leaf 0xee1bc33863) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ba2744d81d) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021e434839) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622bc56831) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x19a32c6284d)) (.fork (leaf 0xe21bc3382f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f637c6d85b)) (.fork (leaf 0x12223c46889) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1696cb29a)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1ba1742d81d) (leaf 0x12222408809))) (.fork (.fork (leaf 0x820c417811) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a224446889) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ba3446684d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x109147) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1762b4558a3) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1a632c61883)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ce31c53867)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1ec3583b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1622bc48831) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1816fb2a8)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xd619c31823) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ce39471863)) (.fork (leaf 0x1422644b889) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1d439855) (leaf 0x122894))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1622bc5382f) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b232462889)) (.fork (leaf 0x1d61ec35863) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1171a5) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1922a444809) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1f63cc7587b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 52 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x173ee02a0)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1021842f851) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1fa3746689d)) (.fork (leaf 0x1aa2644a893) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de3446788f)) (.fork (leaf 0x1e61d439863) (leaf 0xc8589310))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3bc738af)) (.fork (leaf 0x17a2b45582d) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1181c5)) (.fork (leaf 0x1d21a433849) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1c629451883) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021f43a83d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2b3)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1d2394628a5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a233464851)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b633c658c3)) (.fork (leaf 0xfa1b43284d) (leaf 0xb8569236))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15229c52889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1c23646b859)) (.fork (leaf 0x19a2744888d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x5a034)) (.fork (leaf 0x1722dc4b837) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 55 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(start h 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x14f8ee)) (leaf 0x1822e45a899)) (.fork (leaf 0xc217c2781f) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3746d89d)) (.fork (leaf 0x13625c49883) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1bc2782f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1d62ec578ab) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1aa334648c5)) (.fork (leaf 0xd219c32829) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1422744c821) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ba3646a895)) (.fork (leaf 0xf61cc2d83b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e22c456831) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1568fc)) (leaf 0x17a2d45683d)) (.fork (leaf 0xea1b434865) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d639c718a3)) (.fork (leaf 0x1b22e44c889) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21dc39837) (leaf 0x123896))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1f63cc698b3)) (.fork (leaf 0x17e2bc5588f) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21b43582d) (leaf 0xb4561234))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12a824))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x2023fc778bf)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17a6ed2a4)) (leaf 0x1762cc5583b)) (.fork (leaf 0xe61ac32863) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023846f8d9)) (.fork (leaf 0x16a2744a815) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x19e31c4784f)) (.fork (leaf 0x1e61ec39853) (leaf 0x121812))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1be3646b897)) (.fork (leaf 0x14624c41803) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1e62dc59893) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2023045f8a1)) (.fork (leaf 0xee1a433827) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ba2744d88d) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ae35469853)) (.fork (leaf 0x1021e43a839) (leaf 0x12581a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622bc56891) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1da334658c5)) (.fork (leaf 0xe21bc3582f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1d22c454889) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be3746d85b)) (.fork (leaf 0x19e2bc4788b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x2402803004003004)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x16bed029c)) (leaf 0x1822e45b899)) (.fork (leaf 0xfa1742a81d) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x340580a012223846010) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1da3746684d)) (.fork (leaf 0xfe1bc3384f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1e23bc758af)) (.fork (leaf 0x1d62b45588b) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ca324628c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1ec3583b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1822c456891) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x184f022aa)) (leaf 0x1822f45a89d)) (.fork (leaf 0xe61ac31843) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e6394718c3)) (.fork (leaf 0x1722644a889) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ea1d432855) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1de2c45788f) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d236464889)) (.fork (leaf 0x1d61ec3582b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3ac6586b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x13623c45883) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x2023f47d8ed)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 53 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1776e72a2)) (leaf 0x17e2ec5583b)) (.fork (leaf 0xd619c32863) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16a2744c895) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x19e32c4784f)) (.fork (leaf 0xee1cc31833) (leaf 0xca58d240))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1de33c5786f)) (.fork (leaf 0x1da2b45282d) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ce33c648c7)) (.fork (leaf 0xf21a432829) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d239c54869)) (.fork (leaf 0x15a2a4528a3) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be3646b8d3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762dc598a3) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2bb)) (leaf 0x17e2dc5783f)) (.fork (leaf 0xee1bc34867) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ba2844e89b) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021e43b869) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d633c6588b)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xba56d236))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1622a452889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f23646b859)) (.fork (leaf 0x19a2b44680d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x72064)) (.fork (leaf 0x17e2dc53837) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(start h 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x150870)) (leaf 0x1f22e45a899)) (.fork (leaf 0x1be17c2d81f) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1a62cc49883) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021c436831) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1d62ec5588b) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1aa33462845)) (.fork (leaf 0x1d21c434867) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1d239c72869)) (.fork (leaf 0x1822844e821) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ba3544a855)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1578fe)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1762744d88b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1e234467891)) (.fork (leaf 0xee1cc33837) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1e638c69873)) (.fork (leaf 0x1de2bc5382f) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d6334658c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xb6565234))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1b235c6a899)) (.fork (leaf 0x15a2744688b) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x85)) (.fork (leaf 0x1722dc53897) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(pinD h 55 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17def42a6)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe619431843) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1d639c728e3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xce595242))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1622bc558a7) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a232463889)) (.fork (leaf 0x1d61bc35863) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1be35c698c7)) (.fork (leaf 0x15224444809) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fe3ec758db)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x18e31461883)) (.fork (leaf 0x1ce19c31827) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13a2544681d) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1e6354698c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1e22c4578a9) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da344668c5)) (.fork (leaf 0xfe1bc35867) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1762bc568ab) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f636c6985b)) (.fork (leaf 0x16224447889) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11620c05803)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 58 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23c458b893e87572fb41c38b9713950e964ed83a487530e341c7826e874f0dd44d383a593be09ea194c32904dd0e865f4855f072b02ac12543938dae296c356438b824a049c13c4389972e2fb21bec97112ea09c2128cbe904aa30cc128437781562fa21bacbeb134609144d3437386de0dc61c2838104dd0dbe195830886cb0e2c1c4826e80d70a14045808f04f200dc035812286c7419483a430386063ba21b0c3031dcd0d7e1818ee486bb0c0c77142bb857638121acc2bb1c050d5e15d8e0086ab0aec6ff4353857637f20bdc17b1bed0d460bd8df4869f05ec6f9434d82f637c21a5c17b1bdd0b261648dd486930b246e94347859237421a2c2c91b9d0d0e1648dcc8683002c6e2433585c635ca18ec2e31ae10c6e1718d6e86330b8c6b6431785a6359218ac1831a990b6616c8d3c86270b6469d42db85b634ba179c2db1a590b3668f82f3059a3442188c2f31a190bfe5f082fe82bf2f740af40af97c202ba04dcbdd01350c3e5f88b97061b22e4544430b92e62fb2184c3f907cd0c1e3b986bb0e710c16142862d12fa1882181cedf00023b82170cdd70d8637620f4c1e917c90b5e08c8033023d0b5652e8a5f04e10b466a28d47059718dc5f342c99b920a346e5417b9bd637b40bbc1770dbe2fa40bd8bf082ef2f940bb8be8858f375c6168dd8857737e41518dfa830b36d46d98c291b19002e0058da11b61002e181818505c635d41698d6705c2354c16c8d4305920b1c16582d105aa0aec005907320e2334a005c00b19c10aee15d8cee85ab0b5467c42d185a2341a165c2cb1a2d0b1e1638d2685930b5c69a418585c60b4c0c182d905b636246c58d771af235cc6b18d651aaa353c69e8d2f060a0b341648d0f1a22342c67f818519f90c1668f81131a310c0e17182d3030636746cf8d8d05f636146b98d651a9a351460b8d4685f736346bb8c211af10bce1798cfb050633f2179c2c919fd0b8e6b482a11ad50b4e0c182e11aa1060e17182f305a60b341648d211a46346c6878d111a1633fc0c18cfc85e70b6c69842e385b234fa170c2e105b60b5c69942e185b2350216dcd29000634aa16ccd37050a34e216bc2c705a63492163c2cb058e3452165c2d105963412168c2d505a233da16ac2d505ae41c48378cd085af002c66f42d5857633b2169c2c7059a344a163c2cb058e340a165c2d1059633d2168c2d105a641bc8368cce85a7002c66e42d1857633aa166c2c705923402163c2cb058e33ca165c2cb059a41b48358ccc859b002c66d42cb857633a2164c2c719e20b24165906920ce3322165c00b19ad0b2615d8ce4858f0b1c164906b20d2332a164c00b19b10b1e67382bb97c2338a005cbdd19a900260048c6d00150aae0048c6b00150aa60048c6900150a9e0048c6700150a960048c5d0015001e0048c49001500160028c0d000d0a8e0028c0b000d0a860028c09000d000e0028c07000d00060008c0500050a360008c0300050a160008c0100050a0e0008bff000509ee5f18bdf17f109e65f08bdd17ed09c65ef8be317e909be5ee8be117e5099e5d5800a84cb233c0034257919a001a124c8cb000d091e4648006848b231c0034243918a001a120c8c3000d08f64608006847722fc0034237917a001a11ac883000508c64408002845f21ec005422b90ee002a114c8750015089e37c8006844b1bdc00342118dea001a103c6f3000d0806378800683cf1bbc00341e58dda001a0f1c6eb000d0786374800683bf1b9c00341dd8d56000a0ebc6a900050736353800283871a8c00141bf8cae001a0dec655000d06ee32980068373194400341b78c9e001a0dac64d000d06ce32580068363192400341af8c8e001a0d6c61f000506ae30e80028353186400141a78c2a000a0d2c6130005068e30680068343182c003419f8c12001a0cec607000d066e30280068333180c00341978c02001a0cac5ff000d06462fe8006831f17ec003418d8ba6000a0c5c5d1000506262e78002830f173400141858b96000a0c1c5c90005060600385c7000905fe00385c5000905f600385c3000905e600385c10009058e00385bf0009057600385bd0009056600185bb0001054600185b90001053e00185b70001053600185b50001052e00185b30001052600185b10001051e2d38008825f15dc004410f8ae60022084c51f0011041628e8008820310a400440f7884e002207ac425001103ce18d8004819b0c5c00240c9862a0012063c31300090316187800481870c2c00240c18612001205fc2db000102f616b800081770b5400040b98596002205bc2c9001102d60c880048143063c0024099831a001204bc1890009024e0c38004811b060c002408982a20002043c0c90009021606380048107031400240818186001203fc0c1000901ee05f800480f302f400240778176001203ac0b9000901ce05b800480e30224000406f81020002036c07b000901ae03c800480bf01dc002405380ea0012028c0730009012e0388004806f01bc002403580da0012019c06b000900c601a8000805f00cc000402d805e0002015c02d000100a6002802b000d009e0028029000d00960028027000d008e0028025000d00860028023000d00760028021000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x128c2a288d70a71006e1548bf115fe14643608bef0ab628845f5853d085e2c8480b8fc11f9e1aec7a78f2d20ba3f848148a151f1a289c82b8a291f3a3d6c50e8fb71d723eac8258f6b17da13c478e8f3d1e22008c7828003003a235c00d85450946113c4a188bb11fa254477c8eed20423bd47818f0f1e363ca479c8f491eae3d9c7bb8555014640f44e881bf13e23a547bd8e9b1f123aac7cc8ebd1f4e3b247d98ed91f7e0d847e58ef31fb63c047f58f0d1e323c9479a8f451eaa3d8c7b98f851f2a3e947d88fbd1f923f5c7f38ffd1fee4024809901d204e40bc81c90412092414482d906306c6418482c904f208e40fc81b902b204a406c80890051fe61c0c7f287351fa61dd47e38ed11f763b547d7835f1f463bc47c88eff1f023c2c7b78f170ac1006e29c800317da22b413d88bb17e21eb400e8423173a2e3c5ca89b917d2196411c8817091213bc04e84910035108e5f58bed17b227445b589f113da2e0429883b708da2462059c68501662bfc28c86bb0d821ad41228bef0a3613344e8842f0ace108c45688bb173a2e3c5ca8b2104f602c45f486950d261f3411c8b77091212f42774575877a31341df457397da28d457f85290006212437f85190e6a079c26784cd115a09ec31184c4899f06e426745718d0214645f386b50d7618a4317827104f60ecc469888b123115be5908ae489eb2bfc46b84f50e062c842b6cae7198e2b9227acbe503e607b40bb8c3116460e6225ec09d003502ce5f68bf109ea22e45cb84bd016515ae39a85698eea1de45fe4567854e15522b0cf5f1e423d4c7988f428ab73fbc24c8ff08aab135424884f30a4115163a487570e69028e45d8bf1173a028c5f4849904721222051cb8f172a26e432c881709de0274051453da066153c81a453997da13344e58533171e2e54298453597ce2fb445988d3099a272c29988fd076622240df8b390f9914ce4a48c75128d14c61d9809d037e06f4003877510f914365f68be503e607b428681770a060c3c24e8bf1198a262c297c8b9139514a648a8cab12250aa682182a92089149662d83ec8a3f077c0f0873089db2bfc46b84ec8a3b2bfc46b870d15c9146e4c5851a89f32eec5ec44f1a0162c2480644d18cba1a1a00cc4d10032235c57f804b005600b408e82b717ca1c0c5908ae5198e2b9a276cbc714a62baa268c11700a200ac268801911ae2bfc3818b2115ca331c57344d183e605dc5f6811700a200ac5f281ed03e62c8c618839889372f940f681f3164605dc618839997e2294c1874161942a058200cc59b003102ce2768bec815f2fb451789d2813f0864143409b942a134200fc70315d9006e24c80a280330064056803b0596007400680af0166026c00d809e8033012c015802d183204740158051003205dc60c81f3005a02b416584f100a200b40158041007a02b400f8bed146a00640bb8c1903e60b2c20d8aff09360a1c145823f073113c627882870516086c57f8bed146a13e228dc98904e113c65f68a35007a010420d8aff093513b636b8b97117209c44c489ca89370a0c00688490dfe117424d873503861d143a184ed04e107ce0f98be4816306ec100827a81471de459a409d929e25445fe4019814602b401d82cb003a003405780b10032027404d40a38b36306427880a3005a02b400f8287047208fc01682870516086c025802b023a0b2c20f839915fe13e228cc733191a1cc227ec8b3099913e601e803b10be01043428be717da00fc00182830e060c1c3998735048a1ad43ba8779099a22cc456827104f6262c34a81bb13a21f345bb84ee89eb2fb45f88b2911722e5c24e84bd9316272a1ccc41f17da00bc0168a1d144228a45138a1502c22fac1f3839d131a0e6457f8bf1007a217c5f38bed00821c0c39987350d821dd43bc8bef09de10bc25e89cb11761212278c0a3015a2bfc37f8bed05960a0c006845d098909160de83b304f6091448944ef971e2e545fe44ed91a622cc49f44e588ca313423344d1944228a45f5838307cd133e122827a88db0bc423644cd97da274c65d89cc8997099413d44c59642235c5e282d515d912f621784b708c112be749825b1d2905865f688b902c112b60ba850303e9128e4a08cab127d028e5f282b717ca0b2c028802b03e607b40518be8894322745bc8a70814702b411c859b0a062fc45f688b90a1a00ec0258041005e00ac0168283050e2124051811d083e0584343865b09390e9e1d38bea893b2fc41eb830e803f00f400e80210076007a24dc7330e7e1cc2241c98f04e112062cd85a108f32bfc23bc703164211d646b8ae488df16845298ae888db2fac4b98a21074a227c4d440ad815a2fa222ec98b0cb61eec3104457887a0c3a1d5c8490e1a11520b0ca2114522fac1d583e682bf224448a40a3942a198c343401f8596003c0068be701361b0c051815f003e058222ac5eb15fe1cca229c325063e09ba227c27b076622b44a3409997de11842348099092a09e2225cbe502ea140c0f4432986620ca2216c28d0f521ad4356442b82ea1212214c7a9084f2df45b344258f121e3c1d2442393a632a44e841ed83da2f92208cbb316ee2c1c5e8440b97ce253c4a887c90fa22ddc5b98bfd102e102640a83b287bf213442a8bfc87b7250c653894687b32df45c083b887af296452d82708767254c4a6827a875f) (ReplayFast.packedGroup 6 0x3b1415e8ec28d533a847438e7e8d4f3cf44aa8f3e8d4b0f9460f83ee8d472b245668b668a0b2cac2828bf08d2705d4246468385de0ee2340c2ef17d519f65f482530496123403b85c08cf72be43084679928e0f6c24588bb17d918561d9861504f519be0748597052507c60f88be48cdb2ddc5b98bfc8cd72fbc5be8b8117d60bbc230466987d631441f246579642171c570465593ba27645fe465397de0bac24a84648ca3152423044898a16134a1a0c7090e1e09c2111c29905110886111822104dd0c760cc81a112250c561e689e117d50bee38e871f04e10b8e5f7843709b61182169c48917e10b2614185d6858f1c64389827085772fbc24984e48307235c57b891c82f72f9c3e88c850f9904365f38b7b0d721f22005c2c70ca20aec0bd82d91bd20b2418e83150016060c16982e31b8a371c17d810d1af236d43348d46821b35346b283411aee36cc0868d54868335cc6af8d711b0e36646d08dac862b0c546c08341030a365218ec341030a0c746cc8daf0016371a328ce071c250b1e7138e250ca20b1c70a465185b237941a883590693381c70842d98692194418d8daf05b20c746cd46519b860c6c6d08da886370b646cb8d9505f60b6e1668d7c85b30b3418a8d82859b0c6c328865305b20b6c32782cc8ca70b446a546518c3e356a327cd1900d2346a326cecf000e3b42325cf05000a3c1a324cf1111b63c4a323cfa9083e3eaa322d00b1602403229ec53d206a1744819453d8a7a2fba321d0550556415a19ad05d0012417a18ec3151b0e0cd430f82d31ac50c5618e864305a20c52321c61f1abd19065f68ef911763bea125c24b17d118fe5f7842f013118ee5f38b7b0c731b043e4463797ca07ec02d81ec8c3f35540568d568c3b36cc6da861b8d3a1a5c13d461984f60a8413c46178bca1cea30ac8971239184e5868af315cd18465748caf15c518363e78be68c173fbc2558ff08c13257413d46079492181657c8ae68c0705dc056824a8c03235c57b8ae6893f3fbc24f8ff083cf2f9c0d1827b03ce08443e545ff8bf2205c04e45fd93422faa2fdc7c717cd07865f285b103c21daa2fcc81b103e0eca2f8cb65196e2db212ac25517d117765718c9115d517565cb8a5316c9174e5258a4d04e117465c48be68b9f03a420d83e88b9b03a42cd83e88b9708542cd82b3050d17260b9824a8b8f23a4477827080d317e40348be48b8b2fbc26e843908c1170e5f7843308c6170624a849704f1137e06a80d904dd135e26b84df17f516fe5f589a7194626a22dec2890526311c41f45bb93462faa2dcc549086e14fa2dbca7117dd16d67f78a9f1fe116ce0ad84e48b631d9c5f245ad97de125c0ad84648b572fbc24b815b08cd169e2478c310911169674982631d29160e34f86a117f915fe31586868afb1e4c3c78bfc8af71e443cb8bfc890726442414579972e2fc42258be88aef2374138453da06640d429e8b7f17d515d64f889eb04f513b658b84ec8ae72a845538bfc8ae3146c5b24561939e2fb22aaca5714aa09c229cc3b3122d14d67218e588a6326ac5f5424591722ca4251401b80360914342401980322fa2297c1bb036e1a12258c4b117f514365f281f3186207b2025c09d122d00b615b81228057407c1539020803300b4015804b003213d227ecc41051113d61598122899706cc26544f18562027a267c2bf0245131613d8897135512f660c811c89370fa462c83e488ef1c0c573446d9eae3d9a22ec7031642235c2b6442d9f6a0a947db4019805a00ac0258019023a30645f4442396422bb2112d03f04490c5e15b811c85e326144c683e485530aa482442258552411a0dcc57517d5058637e86d70859045e5c98b8d17f902ce5478bf08137212404d405385e2014a051c92d124e245a04dc70d00a1014e4508bee80a31cd40f3873280832fc45458cc5151d006e0dc801a807f084410087308037006c13d403d972e14ba01dc225040e1cc2017ca29142a0f9a00dc4cf0492244a00cc051007a00b40158041015a045c01f828300322fb427a8bed146a14342cd8bed146a000c57f85710a5215cc145885f17ce146435a86bb0c52133c27e82708033045c00c8bed00a200ac2cd849b15fe2f1c23b401997da045c028802b09ea02b408b80511c7a00f470a8e07009636cc01d8d8d005a35dc16883150056346416682db05b2352c6b0831d1b0236540208d0b0622347417983131a92357418d8d7d1b2236ac6de83471b4236946dc83451bc60d3c1ab8e0f1c3a355c6ac83191af6363c6d18db70686377c1a683551c1a386471a8e47062e0cd46c28d991b5e37041a48de706a20d647088e211c72392c7308341059237a40bd82bb1c26389471d8e4f1cca39ec5f68a351d8600fc02980030506143400c8bed0506003422e86ff15fe131200ccea7050e0a2c42f8be71cce3ae417087ad1cea376c72a8e91069639741a98e711c163a3470b8ea51c623acc7218ec11cb23b347368e891d423abc75f8ecb1dba0c0c059802d022e0a1c5f387ad1d4e0a0c0158051015a2fb451a850d1d86006401f803d00a600bc0208003003a00440068a1d144228a45138a15013605845f58bf1083a106c1f38aff070e146435d86c10d6a2fbc217853504e218843378b210036108c456827b0ace028c4e889ed0e062eec2b5442397ce2bfc28c8b210d76))) (q (q (ReplayFast.packedGroup 6 0x1f7610a81528fb72a6c54e827a887b10f4217844317de1f665bd8b668faf149c3eac54f16cd10ee3868af915d910e621c843a8fa70b9416e47d18086036c35647cf843e087413747cd85d20b720b7c16f0df51f2e0fb81fb04f11f1e3868aff0c211f062a4853e8d072fac2a78b7b17de2fac1b883f90d05174615882990525169e2d38bf08a9f17442a78bee8cf71c3433d478196f229245b34771867a0cfc137464b949e29441384649949e1046459874e8557284c1558855082119160b984848c873d747b846419eba3db230fcf411ea10d3678f8f2e86270c4c1a646199d2e3aa22d1ce971d59154e7368e8288a739b4744434b869639621bfce191c69035606a8e2e86f73864717435386a6192c74c435386a61924742435386a6191473743538696190c72d434b86861904722434381aa0d4c71840d586960d0c70d4039801e0034141806308a600e2045c28501aa024410b808a84270dfc4ad896106f61862107c781041e084a29ec8550556287c5838b8517a111262d18552859b0b343b842f3859a3694179861f1b750d2e166834b0892369a015c02b0a791aae01586aa8c9b193435547bd9fd63ff23dbcfed1ff51ed67f58ffa8f673f2c7ee47b19f963f6a3d7cf9906bd1eb67bb8f8a8f433de47c4479f9eee3e223cecf571ed11e6e79c8f488f333cec7a447939e763d2a3c3c3571e510c0e75983028f0b3ad418147839d223a923bfce631cf1002e0058e508efb002c72747719b4a0d2a166c771059a35fa3b8cd7b1b250cd6826833486b3412c19a4351a09a41421a4d04b20a10b6616c8e3886230b6471b400b85b2002c71d42db8622387216cc77106920d641a882db05b2379a3b8c3111c451b1e1888e1e866b413c19a42a9a0820aa229ed0310a791aae817853c8c9f40ac363402ba01200aa326d00700550d8680283608c8f400c1b0435f9f4e0d7a1aecfa506b910b67d1842d0c8e3eba216c42d1f750d5e77a835686ab3bcc1aa434f9de20d3a1a6ceef06990c0e7608302868b3afc1a243199d7a0c62189cebb0625192e74086499cd6191672b86439c82190671683538686385a1a5cdb905e50d0e30f864106a60d2c6ed8db7068519067038e0a8c3f368c224cd7b1b1d0b4668582d086c73424168433586c60cd4321905a866b0cd4831436386c61124321905888930cd4830402b805640743229012805700ac813436186c2406c322901086c300ac812435f86be191c7d9435f885a3efa1aec35d0c8e3ec21aec42d1f790d5e1ab835d0c823c0a1aec64b1e1d0d5e3248f1a86ab0d541ab86411e010d5e3258f0c86ab192478c434f869e0d543208efe86ab192c785434f8c923c5a1a6c34d069e190477e434f8c963c221a6c6491e290c0e181834d0d563b321a6c64d1db50d161b083450d563b2a1a2c64d1dad0c661af83190d563b2218cc64d1da90c4e1ae83130d563b1a189c64d1da50c46188835705b637841a743119c0e383a179c2f306aa0d341a28ddc85e7381c70642d18632187c168831305e60c44327443d88922fc421e8a4717dd1dbe52886b90f520b3a313ca3517d9054e146816f02a5188614286270c411a0657f847488d32dec5f78b8116fa1a04234441f883e27dc1f5476d851a10d40ab81528c2f1ddc30b466b96f619aa2e4cbe9172e2e742e48bf08ed703a410a82b30b360a4a2d9cbef092e16ca27cca2f146a034c1f64009801213e22bfc65b0afd1da65cb8bf1173a10ac5f44457885e115a237c59b08dd0e4e1468392860b19943d283048ecf2f9c3e88c7b0f9d064e151849702d607dc0ad8192897b12f409044e589ca2fba0b0ca5b02c1032e15080ca8ebf1dac5f2475d8ee22f92242c48517e11d6e3e68be68eaf1f2c5f347558fa22f9a3a9c76d17c90ee61dc8bea8e9f0004444474d94e62fba3a4ca9317e11d1e5468bf08e8b0014468474395122fc239fca9117e116a615585a88cb30a8432c472b93522faa394c9d317d91c6e4ea8bec8e0b26945f542dd80020b7237ec9a717d5183e001860e854b0a9451e446188c22fba37dc28d02a50ede1db8bea87770eec5f543bd877a2faa1e0c3c117d50efe1df8bea8df30a8c37d46f7850a022a356c283007107be0f78be48a4311a45f7445f88be2fba232c46517dd118e2318bee88cf119c5f74487890e2fc2247c48f17e112362468bf08917122c5f842a7854e14820f5c1eb17c901f6001807c859f0a34356424f849e2fa2126c24d17d1001e00382ce84a7094c5f446f594ea2fba379ca7717dd1bc653c8bee8ddf0aac5e846ed93a22fb2375c9cb17d91ba60048bd88dcf1f245f346e594de2fba2d7c2850c410d1e00485ae86371c0c57f873685b70d1c18d8dbd030a36fc6d08da51b220b6c6bb80eb1af10c6e6d0831a8dc70acc14945759ef615d47be46e197ce18d45be86c30f911b7e07380e304dd1b7642386350d15101e2038a0d07d11b6e3ca83a48db32f940b481f703e51b5671e877b1c7d12862508bee887710ec137458f8012163c2d744ad80da00dc25645d7850623642fb85d68da727cc4fa8bfc8d9f2c64365cae9195a2b82327c64f1a390c6e18d8da88a7b14f481c46c78a7a40da168c2d11a91187e30f8d58865f0cac1978b2115c11b1680a8b1b202d1ade7bd89e11ef91ace1b883fd07d9084e3c3821304f61abe00282788d57) (ReplayFast.packedGroup 6 0xd2e17082d106950d0e17082d10685061617082d103091dfe005877e8c9b0d8c326402b86c600aa355c3630d550d861b183608c8f0d8c32345ed8bda1eca3d8c5ed0f610d764dd835c86bf26ec7cd835e947717b47e34a398bda3f2251bc65b0cbe09c244fca270ddd014e44f805317d50b0e2b184ff083a0b0c2c68346946b196c32f82d4946305cc37d4a2397de09e42e082ed08c5287e4528bec94332fc4509c17504a528261478c270521280e5f58271130222442dd4a018f4e2fa415889cb184e0a3a4fec6a91cce39c24f6c6170bca1ddc4f6481d9042207413d49fb80c609ba4fcca250ddd232e45a88ca93ef1c1464f86fc930325fc4c0827093eb140c0b881e893e7034c08f49ed99061cd2109cf3d04263cfa4c9ca11132527a6193832d04dd1fae5e287ea93cb2fac1fe81b893c7166c1b749e194821f6c37949d785620a3a4eac8530e65274e16882e1068614d41a586d51c5527465178a06939f2f9415889cd82ea07c24e5c7a717d2086c1588290938b1e4471e49c385f62b824e0c8d311b209c24dfcaff10dd26ce46b8ae6914f2a7c2548bf090cb2bdc575477d8c4e28bc24d400b85c21df44328e290d8a26cc00548658622002a362c90b1c2917b67e08a611f850b861708be686c71b145f8901710ca25e2168c2d10bda0d8a450c8a1114e2faa4ddcf9f14523e724dbd053066926ce16d82d8902320445f549b181a20adc45f499f81a2267a4d7c50109a526ae14f89130dcd26a606e887080b3016400c86ac934f2acc558827a8a2b14542818ae48fff1ffc5f749a58a2a140c575424184821cfa4d1c3fd07e126863bb87030635267e0318998933b2f0c5248b7085fb0b744ae82fd164224fa4cdc27106821ad40cd499980861ab24cbc6b50e651f9e5f7827b0fce226412b891c932b2fac44f89938c6a16ea298cc790a61015e00c80570d5926465f78be702c605f435f87e7044e18324c7c50309a525e65908be492db2bfc00f496b95be2b645b2496991722a524b3cb050d821462427c84f10b202724b2c5eb15fe0d04028496385d2257248ac917048624524b0cbe500ca2f94289817503d121fe38189388d9309c416386c910fd080637382010eb520a65f388531051257617c82dc92b72bdc5f74959808e1ab24abc1a1033a1a12120c2410e8515062a0853e910b221448e494b8abe14fa49ec0ab011524e63b986bb060e31cc39d493790be1232499c4d517f524c6158828680132e5400442498ee609ea0d9c6eb04921c6c0d9827a925f3fdc7fc855b1fbe3f92496c32d064e2312495cfe51fe524a671e820b1c7d249e36a8e2b06f51d5e2a685a885e73d7c7b78f80859b2f9c3ab8c810eb50616166818505e5248e5bd8be692271b045f349119c7a1e3471f490f9fde2acc7f8490b9c7a07fc71f4901833e1cd247ec953105d21fe16a887e91f722942af888691f32fc41698c4f091920662f4881910a1220e5f3829f11061aec108873891ef1aec3c6873890db0b545b3473790da1cda478c95310a1234652e88ca80132c7400448cf95fe2b8a466cbe70d76213430648cb91221d3a464c51517c912465f8824d091a124c2e0849104b22fea463c339066609ba462c215042e09ba461c2ad0515032e05480ca9183250c6528944917f0a64145445d95fe117245ecf5b1ebd22be02d81ea91532fc47f0855b0f6a3f9c7fb8860914f3bac0298eec914b2e5c2b28bf091470ba413748a19dd6227c776485f8926217a447c71b03661baa446ce93103a3a52250cbef14922bdc35f84a091130a7414b8bfa910f2dac6638b68910b31cc48d488397ce0a7c35d860c9103081c30642b9857214441a3487f84e21ac4167487d856e046243dcf731f0921e615b82868fa301943e8424997da22b438d8249129121de159809e820b04145fd4875876609ec456894890e71dc4438c3fd07cd066e399819b0e7121be1a08ae286370c6c436cc810e691a9620d86a490d322e458b894890cf0c5413c4865a02a145480b48618c9a191c154864f069208941ac485f89222fea42ec8b31126292c3a7482390462fc242bc3eb18a60f9a425ce711d0d20be4178ca5109521462f48840909717d4590894490832bfc41ac917193e2462417c5f51642250a416c62d0b5d060e1d9827b1132060a414c6bb0dcd208e24884fb0919201e5f683a504f622b438d468d8bce245c40381a118ee1a3240fc6290b5d206e2f489171033068c39a4813922a067448e44c597d60e9c1d28633098920461d2827b112e1caa244c4dd0911203e5f5889d170e16ea406c5eb160a2452405ca210bd618d442986868ff321243fc480981d20acc08c454f9716153c5f548078342067434441b78dce06dc306480597de1f6c3f340d781ae036c1374803908a1fc441f46098c12207441088028c1320644108823103a18245fe480392be09ea282c5050a1624fa400c21f043a1dc23ffc6bf15661b923feca5d05aa0bec16445d1843217423fdc8450ff31bfc41f47d58a921f523fbc5050a0224fa3fac5e105911fce38a871104e11fc6385870704e11fbe2f182c88fdb10d4219826e8fd71c5c5908ae08fd309ec1d988af12911f9e5f786f10de6226435f827a8fcb1bcc12385b68fc7290c52282708fc32114386883e837f2fac319875b037e1bf23efc54f0a922daa2e8c0dd0ba1)) (q (ReplayFast.packedGroup 6 0x211c37346e597de1b0444e86e5197a16da5d4c631074d2e9e0cf827a9747166c06e849a97430bb422f45238a9e148c5b64b9d85ea0b72589c845136d257e45d82f9127d10ae5f8855f08552506589895f12811d365f7874d19421bca0fec1fd03f22fea315c62b0b5d2e6e31380e907c92e665758c8f15c12d7e5f38b7d10a61ea45af4b938066017c0f54b819ec62dfe7fb8f731fce3e145aa8aa896a7037414c84fd89fa0a2a5a5c41b118e126a2d8cbe5058e16c2599cb21003d1af63b986bd0e7122ee45d8bec965f22e45f6498d931a2fb244dc89b0a612a1e2e3870087ff0ffc5fd428f8512308c147486f95f221ba3c1c7831d1639fa51ccbef16f616da4cbca0d12f6281a3d8cbe716f606da0dac689036a1a1a248c49117d119f64cc82830d5a09c42f789968bdb19f45f8435f86be17b21a7c35f0f610c6618c834e86230c4472548a185b239322f6ca390bd90d5e51c8fd886a70d4c7bf8f9286ab0d5445083571e5528ee1aa8f2694330d54792435386a628ea1aecf9706b903b60768b528acb15945f448c9965e232242dc85b17cd037e55080df056e0a2a3a9c1630ea520b60a7882c93ef056452e87ae8197009c06548838532220a0dfc1bf17cd1a0e5be868292c70ccc1c08962937728845bf430d861a2fc2206c54f0819244e2d089ba914b2fa45cb88a51431232e46988ca853f0a6414f89130e65234646f88d090bb237c42e49c589b62c0438686108ba3165c2e8464993121922349cbf10abe1a4a2a8c54f0aa1175e0308b32894b178c2eb449f9fde3fc424f84a4906f12d4543439793ee2faa004ca3300110dfe10d8837050d09f64e28e3e83cf0b841bf411f8152047a042c08500f2079c3138397169609d413e811e96970e5c5f6808700f22f9c5a5859712e62df45f482b317022f1c5b74b91912a26b25a5c3a314a62fc21d1cb4b17d10e5e0f38bed07460e5c2734b8d8cc2197416a48f585662fa2479c8f511e609c25c5cb9716dd2e2657f891489cf189c51780e907d5138e27384e317f52e165be8b6a888f1114223826e97071e9c5b340e181c21bda5c0cb97170103be07783e6970309445f84b7f8c6a2d825bac5e712352d8644e8b8713592d7e35a86e696b32e5c5f8463b97ce18d4429863a83cf235c0f34b559f2a0d72214ca5f085109ae5e28a8c84d309a413583e68ea71d4c5f7425580ca1ab20f3c079010e2fb40f3825496a703bc1374b3b81ba042a3a9c7db0d7e1d322efc5df136d09565f482b304a209545f8817714a62c5c18741e797d20a840428079010e2fb410c821b18822f9c4b98b7d110e2e5c50f8bf1049a05dc0ba8be50c6a2cec07484f5164201a449f8943115a079c3818752969b1ddc3a94b4b85660942377cb850ddd1d760cf81910eb92d2623185210d862c043994b478432252a21fc43f088209ba562cac517dd17662ec82c8805b01840164b4188360fc259ec0ed0ded2cee15980e90836047a59bc0e101ca09ba406c89d1019048608f8c0f02412cd62e985dc885b10b43d84b33819e26621e9c3d317da1adc5f54b31823e30440914b2d9f022cae51d8f9106a52c8e71e857b1c7d2c7e71e820d1c7d0c5e033831684931ddc12446db9c7a38fc48886da87a73dec1e98f7c963736d40998db2962b3cf462b8f3e8aef238c2bb4b0b8e3a295c57043af91720eba584c3f917d5153e2a78be6960f2fc424b816d11f12b4e159811e861b2c5c1864acf96322b1e1638ae0958b1b0457c85b6905b0df4416414590be05040a285c0957f033413c49d59d0e3a6a4c9c5eb13a9261e0fd81da92bb2df44c945a585aa23cc3a744af8b4a12bc5fd40cb8716032a242c485018a123218fc983130e09c2172c2e5063e25724f0cbef16f6278255dc04509bd24ce26c8932956f0a3c60e8286956b039435644df84de137c35647018bee1c04559c5df059112962528bfa8baf1c042eb460b942a17ac34444b19fde3fc430584b095633a4c40e8e9494df0f5c5374a87893212cc5f88279155a2a1a206cb7d08192aa651c8fd6954f18c413d4aa397e2140c2424a9f97e2140c24644a7894e2a7c5f84aa18cce1994138492397d60bb44914a998232306c08d4a97815a1baa549c62b112a09c2491cbeb078230541dd440d97d61034177892317dd10365f5840d07811d1e5f8874919121d1a548c05d09792a3e42386350d0d2a363d38b7d16e129d653a8be495171e9c5f34a8996fa1b9a543c00304f52a160f18752916f22dc3a7424f97d2094c60c824e83df2f940f78c0f03e125b6470896c94ff2bfc5764a7996520c3a53bc8dd0e9d29965328be694eb016c539c2bf03d129c65208a6f972e2dc2535ca41149d29963d3863a94c7047403a811894a3164c1b74a4f972e146c5b84a4d8d4e3d0a523c55f143e2db2522c3fd070e215a10dc21b17d104a6094812b17f5059e0b386fa936f1b0457c873286c73f843da864d05520d8c7f38ff70c8e193c1128bc7136d28f61b888709377165c3c048a9943a289c5fe486197d62df44ca47af80a627043a7453197d614c4382436386c622a2363c36310c110b64dd87ae86a726ec21642e185c21b1a189c8a106250d3e450834e85a30b8416883531d590d5645083548f0f22843c3431185c20c4216dc2e105b50b6617082d881ab0b4417080d48f670b4417083531d51) (ReplayFast.packedGroup 6 0x17542308ad717e2140447e84c5149f0ec41cf83e693a72df43d3897717d925ee5e2897b11c228544e848f3986e263c4794977978a12fc25b84c309822b6438b871f0e3a2f945278c2c91e72d645b8436392ee0d8a11dc23b16c6274a363c9770d8d187e479861e85a32d8c11d82d08f3b23cc3ce446d91e611b206acb6301a91ece5b1823b0f650d2e5b1823b06950d0e5b18342830b2d8c0c24535847614d23bfc23b0efd002e11d800b1cc639ea154c977055108964bb822498d723cc7a94c698476397a633c23b1cb931964798f5498c702a412644238e2e2bdc5e28a4911ae108a407ca21101d30fe4758c3e98c30ecc4604c5d82f62f524abc28d0751090e4ab83a504f6090c3954c5b80d223022ffc8b90e9110262ff84090139015602a86ac98b3106c1f24c57825a106c06984bc984b08041d3436f86ea0dba1f7c3e7184a0fba629c3750161314620d80e907c9089e5f886d1044e02ca4a0c5f5128100e60238038989f02a408d4c4d82ae1bea624c19112892f563ad87670a9e2f52623c04717e5311636186e682cb059437d4c3f94222f2c33189d098772f2c331883e820b11940828461021e119261cc85b09f930de5308a53185b263c5f849a7894e0a844d34c0f894e121a2d1c5a306312c560aa8278959f2dec5c14aad80d207a253bcaf714922b8a019c03300be14324fecb151e5925de5f6897717e240ec5d2903c92ef40ec2b2903c91e73d344798f4d17da25dc7a748f397d60e1c7a746a99d1a1aa22e4c41b05662024031826f118a1722476cbe7129a254c1d9862f11630dbc347c68b18e21a3a440c0eb0836126a367c227110116761308be8863b0c740d08cad123502c63e186dd0d0e0664058436f8dce02c43ad416f82ae05ba120cbeb12de284437e423b9ca6086c72a42379cfe3a2c4fe41dd81ba10041f341a9829617dc60d417982f22fac11e823717da25cc2984179835205e45f88b190482077460b86ce82f303a411b823b02f206a45f68bf1116223b411e836f131a0e0c38d8b6f0c4e167424d436f8b362fc45f688b102f208dc11d81a911da0f9431383e706de28a4479814b0bc2305c48d48f397da08f45f888b10e36146c0ee8b19048123b65f888db14ee2ca418781dd04e2146c3a741a9847a06a45f848e78b42165c5b748ab95523f9a442c8e711da09c23a3ce6718591b3e57f84768b4b1c5c367417982f22f9a171cbef05de0b8a0d4cbed116206a21dcc619062505e6479823717e21eac0bc8bc11156169212bcbef05de2b3a0bccbc317e205343d588f3047a08dc0bf817916de095c4428bed11621d1c3ed8aad17de10dc26d8c0f07722b3e2a4852091e726145f647018cc223b4380425797e22b3c58c88f303ba090211dc23b04ae1d1a607cbeb0c6a303a61ac2ef08bd2f6e2cd8bda98633a4c12e8e94985f037414c89ca985b39c44ea4265856603a4143423d847a09943a34a8b8566086c2cd80e915160a1a614c3ed18aa0faa613c97317d9308e2cd89d69843106c06983e8983f106c06983ec983b09c418f874e9837171c4604b09931a26144b98b0907d930661538bfa982b285451483ee97b703a44984ae995d22d8e6bb80eb1af1091e7398e8717b508de11b82470e8d22165f88c1517ce221458c824103ba30645b187ab1782305c3a74c1996321c644728aff15cd22165f38c150e8e099444285fc9527286479a45fd97d6288431a85fc94ef0cdc59488db0bee2302442c74704ae0994442874704ae09940d48bed14ee2a4c60c48858b260e0c5b1871b0c4e03a41f583e51452236c4424a77930629da60ccbf104e2077458c8240835b0ff406983ea835306b40d48560982f237c4728270982b2fc44588bec98231e8c3d28270981f2fac2fe8cb50e092ba66d08184952717844718a1512351cfe5748cb115cd16fe5f58531152616fa167c71d059d02ce0598ca90e7d104e20983f707d10ee602982ef07710ffe1fa83fe981b17dc6044c0b97de09e41768098981319843fa4c078d861d52602c3191d363aaa600c0a104f125766008b64877325745f54081877202041e04c0397d618d460148a182e61db218cc8a106310c4e4508312868b22841a2478591421e12181c8a10605300e5f58b7d0b75300664b8b6e97ff17042724bf994a62c5c5754bf789b6134a502c75b0dce1a140c880b081e3281407883e696bf2f9c31a8b5e97eb0ac41434bf381ce01843564ac796422b1a5f1ca210bd61a1a5f0cb7d12e62da2213c97b084d2f7e033887c914f2f244c28b64894f129c4538278969b2f942fa8b4c903b20745f349d793ae30744984bdd9c7a1e5471f4bdb9d3a399c2a94bd99fde3fc4557883697af1cec639873897ab1184361c6c317cd2f4e0bc817f10212f465f3862d0f561b9a5e7c5f50eee1d7a553caa717d52ea63b98beb0eee2ea41244bcd800a09ea553caa7074d226e5f589db11352f1e4648b1708552cc60548b308c4318f43104b0f95e22c3c5764bc18f521eac138499d933a2fba5dfc2b3050d2ef64c68b649773153c2a48b6c976b2f94158844a8d371a6c2f3868481f7106c03186ad01f60472450ceb910b63ada16cc8a105b22ecc71942d985b2392a5d9ce3d1c7e38ac61f8e28906f3fbc41b8ff09193232458b8bf0975f2f9c5bd86e6975b197c3fa4bab97ce1e9c5be86350d86)))) (q (q (q (ReplayFast.packedGroup 6 0x3a54558826104ba1aba5c8c05b02392e0e1ab8fe696f30a541494b5993da1862082c1050d0d29365268c6a95d73cc45434ad5978a232452488d710c9050e0a18144933f0ce44cf4ac19f0a10b45aa8aa906c52afe7578344894f3fbc2538ff080db01b455f4aa59c8e319a546cae5197e2b82543cf4318d529fe5be87ab16cd1856510861494cb2b9c6498aea949f12cc7f849f98a6a39ca4f6c5350aa526ee5bc89ba822f045c5b849a7800a187247acb7916e121e67558318896712cc25a82788c0328fc300461587661852436c5e7122d1d161d2887504f60ecc65288970e891ca67f789a71fe110ee5e28a49087519de5e78be48c73294c5e2861f8e1a068230bc6b10d9a0b3a10ec21d02dd17e62fc84088ad7294c5e28b9715190d361a6861e8a57224445b44b784e2178c399442793be0e5a1d8cbc3084d0c2e5be8b82851f2f9c5c3863884cf3a4c2ce8e9482f3189c39440b190d61ba202ac0b101d612fc25b84c309822f9c5af863510a62df402a8a350cc6197c532865b0f4e260414786e107de31b423083b1140503c610d88f5050d01560bc850317ca2f9c5be80b101d613045f6897317d221dc159828704360154380886c80ab2fb45f38b7d098202c4075805502f22fa443b897305660a1c10d8887172a214c370850317ca1c0c31a84bf096e130c0788a4915aa2af44bb830713f22f5423082670616293c1d340f181622f9c02a817912e6140c5f2870316fa214c31a80eb097e12dc26184c110ee0acc143821b105218ec3708bd516d22d9c2308267172a2ec4560897706160e9c1d8839f01e10c2e50d86770ad505e605880eb09820c2c5f88a5317ce2df442984bf096e2fb45cb852b050e086c31d86e102f22da22fdcbe710a620a40dfc1bf04f514ae1598be8851f2f9c5be8853178a1e9c5b386e10a561182058ca21016109ae0548278844f0acc07482868343235c53f40b18162214c5f340b18162086c5f6897300aa12fc25b84c3098223241138be50e062f9c31d86e10c6a2df4230852d110e2e5c5f88501150e09ac61286fd13720682135c39f16b20fba113c0b104362fb425f84b70986130461b898f17e22e5c5f3863b0dc22f840bcc52d08c102c6058885317cd02c61478bed12e6015425f84b7098223245f3863516fa02c45f38bed12e612fc25b84c3098230dc4c78bf1172e09aa058cbe50e0602c402a870317ce2df45af8973097e12dc4808aa513da0e7c23086c308a902c65f8822714a62e5c0588879073e11842f586c30dc21a4430b85fb02f230fa561c5eb15fe014235ec70315f21af2147c28f17ce2df431a805515862f945f68973098613044648a8707de2d640588be70e0624e25acc3fd10150a3e260885b10920a3a561cbed12e612fc25b84c3098230dc4c78bf1172e1dcc5e28a8d17cd27b65f38b7d10a618d4381897315f21af44f6863b074a2e445e0426b84d61dca543cbc311d62742232c52108ca153c622490182922a1a058c7030dfa0e9c4ec89dd0bca25dc343869115e62bf434c80b117fa0af44358ab6844f1c0c5f383070d762af411385fa90f31c0c5f386c108a91dce074887883431794480869115860684624473b8ee61aec39d4aa580aa140c5f287030a022f9c31a837517522a945f2870317ce1aec2f5873a954b0e9c2f289770d222b0c0d0882e920317944808690951703a443b49778eee179439a468b8cc621da2dece29154a2f92082c1990d1501561858bed00aa03a45f78a4916f22fa44bb84c109fa216c545887705660a1c5ac8be70c6a2ebc2de8be517362da43618201052a0a6c08243f5882a0fd41f44a8b95162fa24bbcbed18de2f1402a8bef16f229244648977155531be3d38be698db28a450883e6954b03545524c598cc6316262eca2914220fa2208c8950821203e31a880e987f06ec13d46fb8d861bea616c59d04f12aae57b88d715d92a9636a8534950b25bc61f49bb913a16ea3afc211150917ce50f855f16dd17662f982fb0bb209c2058c191033e1d7a02ac0550c6a2f9a02ac0b101d2130402a885b09fa2fa230ac8350bce185202ac0b100aa2d8c0748aa516b2086c260830b1736221c3278be704021b9c36185bd17ca2aac14d8bed020b12fc25b84c3098223f408245bd8616086c6168886820b28841858b97098a0e945f889bb09fe1184082839f076216f2616c4bf096e130c260898f17e22e5c5f6486d978619744364b5986162d62606c2a104f52e6e56b8add16cd2d8e5be8be696b3130425f84c3096e26bc5f8821b110e2e5c5f64aab89fa2fa2552c0e90162130414382b317d129be3d487ab140515062ab854080ab29bc10c8be88033006402a4a6f81621304074828705662fa24edc8c305f91c6647087191819274e0c8868492f72a945558bfc91e719842f08686918728bc5cd464f852a230a2dec41507e108963278224816312fc25b84c309822eac5e280b10cbe196c63f8a35061616f451088f30f4e2f9a479cbed11e629bc5f28bf10a02235c21188fd08c22f9c3ea8635184916f62a78b7908c102c65d58be7016225ec5f640b1816225cc5f640b1908e1e9c25b84bf0c6a31745be86e7144216f414c80b1112e26b44ed8bec8b7b211c3d3863516fa08044e98bed108e1e9c5e28a2116fa12fc25b84c3098223cc5f28be901d216f410c878116ce) (ReplayFast.packedGroup 6 0x5d45f68973170a287c3b488f9090a2a7c45d8067057e0e2c59884bd099e170448a8627015a000c26683a515fe15e437f80fe8cb30b5430f460b91aa322a25bc5eb0e690c161eb8cd683db28a41f740cf819e1e9c5f340fd86fa31f2067c28f019e03f442486630e1a284421b850b0b2a12242698b0109b6238430540fd80ce033c14784370a16164c386841b01a612245f38845062e04b42698b0109b62834470881b042221f4056830501fa0e441c18bed098a02d463d8891112e19f432c83a90f8a0a3425b40fd851e10dc2c984890a16134c26d870d1602283442288e11036034c20d89a317da28344b780fc81ff0c1c47b81ec81fb2df426240cf851e10dc2c9870d0912336c2c980670d4a308420d80d3071a0c5c07e80ff019e19ba66dc8490bd62884561841b19b60e441c18bed17ce202c31a80eb059e0c5a66dc41b01d20f92337c2b70cdd163e20c855d0b1d012e46b804a819f033c356428f851e1e9c5f3428f97ce21145f78635051d2dbe5b38b6f043622921bbc3770495336617c8768998311b43cf4ba783fa07c248ac7cb03e9035e06b83e6901b1e3437c41eb91ee07aa318cb7d0989182e5f185eb0c1618c40288735122a2e9a3b3c9dd19811ce6510880c8dcb2e1c372421197ce1aec39c82110ecd1b965f78b050dc92e7e3d38b7d196504e65cf813899af2e5c2f845798af20afc5f44cd597e205d454f4cd38b36134a668c20504f10e5615f8394999f2fbc2dbcaf9149216da660c9d9074a17a46604b858f4e2e12064c0c901822fc40ba848a999b0afc225492b8ef607d2395cbf11fc2156c49540b5898a0e943954093812602d40f74ccb8f161952664cbe9057e32fa662c9270d8a2a92661c16b153d33062be87348d4b0cdc3524cbf97d2157c65ec1750495284e5f4855f142527564ea8878924f079c5528927181132e645d86ea9663049459848f997e205ac24b88f8996f25cc5f64cb594b2232a659cb6b198a2d9a35ccb870d7218d442387c89963049408f44f9880227a427c4c939d360d120c9c19304f11fce3f98ca295232f1452e8a5f1521286650c8c9294cb2bdc46b8a64951f197c5474139827209e2344c5e70d1117f665985fc995f2c044d9479d9e8a1e7245fc0dd117d32b607482b706fd0d3679686a70699329620083ee87ef0fdc20a83ea98cb0fdc42f461591ae1852601c37118c90cd65108c0285530aa419a46ed91c22f2c57245618dda32942b04c3b908e30ea64dcc9b17cd32761d98c9c9957254c460818f123532a673f82d0994f0d141aa4ca38bee2eb2213c633084d0d767c0835c9933034464c4ca194763cd264fcf8306b932762fa8944993718d44238200986f0ecc43a85f511812d0603484de8bff36d42c18db286b32fc45cb85fe86930d241ac4b37966e30da547ca210bc22a3a525c32116811046525841099330a6461b4c95830a0dea649cf3519233d1462c4c8f9ed61902634c38318cb0fe41f743b5876a2cf2337c2210cdd314e45988d0954f3dd47c247bf88e2119210fc21f0f7d295e20a8bfa8b3b16746318be88e5731ec39547bf97d20afc1d0478582fa0574553465984f60e9432c45d997d61efc62944038cbe05242ec40fb9422100a06dc0db067203ea30bca570f46185a1aac78506a90c0e18183548f0f1e143c3435186061e1a154c2a906a10d2615483488f3b31943ce4c6798ca3d9262ccc651ec50c461888c6885b30b6463443459d620d12604ce4918cd17ee1ba85fa8487090c5f546cd81a21b325a4cc2b16912f4e0758c5894df325c53746c997821b224ddc9bb17d503c63d380f08c732c5c31c441192e21042345c0eb0d1524060a589009103198c44041a9829206a2500c18117a51d4e0be8752905b052441649f782a227da065c02501951ebe0a881590f5d238e10d8a008faf10bc26e898e888329843eb421d88820872407c80f17d50c764718c088333066418e49638866258a4fac9f517c923464bf88d085ff22ec17f4c738092049c0fd805b00f90c4e639831298fb155463e49f3825210544f941ad870606b2646c2190dc5322e50689d095230bec60b8ae492f7049c54846cd85321b8a30dc38307fa215a167c68517a6186a103c97b1fe1017602e8139023902ce5f886cd0166081c1674c5d918221a403486270231313e21f8c47865a311a3d9c7b30625293e5278fee973f04cc627443f871e10fa292c24b00ee094a058cb9f0161100e201852518b910fe1d4843f0439322674d85a2848f39fc1234b818dae0e62363cf6b1edd0c6674d879b1d6211b41a2879f143210b479a87b51e8a1b1c6328b8086130e0c18442d185a20c62643c219056619ba641c65d0cc209c2640c18b04e131fe1fe837110ad1dbe36b876e98fb305c295827098f314d42294c778642173a63ac2b304320a1a639ce670f6531be2cb821904c909de13b8281049531ae16a884e9893170447c4c4594c210c442741bf97ce0dd45378201037d2bee1fc83ec913f09bc4628a3090b32ec457d8859113d2b063cf8f73158130fe6da81391b6530ae5f785211856118a01cc0e5007130de15b8292909f2f14185440997ce1024427875a985b16842cb8b7d16cd1cfe57b8a3f0e7d2d665ac83128c133a4c3048e9497ab3a4c74a825d84ba30b25e7c2bf02310bce1798b2a8c330c4c30c8ba99d26)) (q (ReplayFast.packedGroup 6 0x13f4222898f160207241a08d0c82133ffc4c6898512e62fac08d898913162fa45f28d1311ae32ec68a82b102620eec2cd88c3040a2ed4034850319fe09c414185e10ee60b0c1f780e9118a0fec51483f317ce13f442982f1088a14a405c8115131e0b7408481c912be2fec5688b170ab2177c2488bee87773ffc19e833f118a2f6a102cfff17ca046c5f48205067a0cfc4628bda840b2f9c7ff898d130a166c1f78fff131a26144b98beb135232ec5f88a53061a2c5c1ac81e511ae166c4618869076618bc4c4898b17d22f9468a88b9103614144a68a29162e294c1a088530bd606845ab8b3f140906e60eb8c8082633ffc5f2859b03e207cc261850300d2230c5f888b90a09046e65d8be917ca34547ff863917e20ac428181f11a2626244b9898d130a32ec4c58be7037218e45f8884515fe0bec46b8be517d63ffc47b83bb02360a842f58b130e6621f45f786c3085e170427284bb09720fba08dc98913162f9c4b9898d130a32ec68981b917d22f945e282b10c722fc43d384c118e2211457f82fb11ee0f1c13d800507662fac46b83bb1ffe2c4c39a891910fa2fbc1068209040a014c13c8081058602a45dc854d0a962b245fd88c102621054034811a8983344c4228aff1316262417d88f70766235c2f58916889701a422543c79336176c1dec7950e690eee4228a2907fa34342f58a3719ce245a0dcc7a705f62f145f48be51a2a235c7ff8d170982140c15881b917d23ffc5f2844b00d2140c17d8bc51a2a2fac1dd854f14922aac2918b6d162e149c2968525196d0eee5f78bb9175a0b520dcc1b914922bdc5558b7b162e2db452385930886252c3498801196e348403987d705420ef41dd8a2900a6204c3ff87e683732fa47ff8be5089601a40fb81fb11ae2fac5f784dd085e302c15081b9162e23041d98617175a09c20dccbeb17ca07ec7ff8bef09ba07dc2178c0b17d2140c0fc82fb0b1a158c2ac89f51a4606e45f58be50ac615646918585039613a20dcc1fd078e06e4047877119a51636217850317d6123469080730372347c2c687d707aa0d1a260cbe505f634545f58bf114a62c5c186835911722c5c7ff8be511ae0ac426083fd1a31130642381e5178a235c5298b1715da22e43d38d2501d628dc0e18d2711ae3ffc26184c1005e1df44348909076618bc29787549a4f07a403488c109460ecc519862f0815349658b88d71ffe166c48188691182230c03484c303d1348e1fd83f303f901ce03f80730499348604380790499347e1fd83f310bd347631380d31851346e1768c2a9a3303746148627127e01a40f484c309820f9a481c9090766240c0da4d179ffe2f9468a88d71a2e3ffc5f28503139d345e5f888b9056207c40f984c3098201a446185049a2b3ffc0bb817507322b241864ba189662e8413c48679efa0f4c43349a98b3626a2689c9851ffe0cac4b98beb07f226342cd83ee9a231704232414597ca0adc31b4143828a050c09f85c09a1b1ad44c947f58b363432051c65f0fea178405149f5851a27d41388a3700d21fd2687cbef085e217c272428f885e166c19b828e9a1b0cdc6284d0b96423182684c1c109c9060e1d988d710da060a683cc71123134163eb8bee90fb07ec43e4bad91ca0bec5d64d03856623141434d0185d2118a67cca5319f133fe0f8803503d101b6040806d078133f63608b7b0de533ee137806503e9233e38688ce99f32f0c58b88eb173133de57b85dc99eb248448f484d9efa3dec426885513cf279c4f78bfc8e77214c39d4cf3912622da678c0dd0c351ee658c8a5312d915e65f8857904f10e4e3dc839285bf0b7c5ce42eb97de09e4175809899df337443c4b3385aa2bfc5994ced97ce21145444cc397e209e42e08cc2952f2a5c0914ceb9f062caa674c2bf16612a265448be699cf06d41d94ce597ca1f2c13c816b03dd338e034893e94731b0451c4ce1811a09e2538c1f702d207c212fcb7b14e1032e065825904be2fea538c98514e11956431886b0ca933160db86cf04f52e9e5f28ba692b70b845f28e2b1c663312102c77b040a2f92294c05305d2256c2944cdf81d60f92531c26f0dbe018c5314cdd95d20b847198aa5048d336e37f893899af17ac582873c99a31e942d74cb797ca07c424287ca99172be45714bdf883603a45ef4b7592a62dd23d9ce7f0f65081e1038fee979f02ac5e74c7d883a10540fe4c7b84de1dc45f94aad944215fa096c627015a034c0968120869b3c741a64a1f8c7a16ba494ce3d1c7e1b545f2892919a1025e0568118811b023404b81ee93472f0c4c285d48447086c3d38222914f2e5c453488184362fd45f4487d84161cd2076c0ed118a2fd240dcbe511860ac4556893e8eaf2fc43f685a689d313a43ab46e58b1216445fd46a587062ef2157c2b3118a0a1a09ac5c110be016c1578135023919f619b8880851f13744d740cf866e033a09cc6e517dd033e5e280cf17ce04e4530830b12e62fb209cc0cf17ce2f1409c8cb7173d04e609c8bf1019e2f9c1478bc50a16202c03382b7083632dc5c2856511f2034c5f88a63023a049c1c585798b820bdc247413997ce21142bc86350cde106c07580cf17ce0a3c5e2850b02722fb2337ca210bd61a1209cc06717e225cc5c28be90aca05d415f84bd11f2121409c457981d62fc45f38845019e0a3c5e2850b17d2) (ReplayFast.packedGroup 6 0x197c32d80b311b60cfc1958337018e1dc41d480ab01c203cc32d865f107620f43f1848e81e72fbc26e84370a8203cc58b81010aca15742af81fd17f62fb445c8c5d12aa0a9c2aa84ab0e9104065f385b917d615ac5f640f389ee14245fd40e1882a30a40808ad2819b10541f98c28818f196c32f8be7051a11440a9821d146e1b0c5f788930fc62dec0db87530dce0ecc3388673123502ce03d8be90cb6197c41d883d0aaa02cc10e848f17dd02ce03d859517ce02cc5e980b502362fba059c65f0cb6155441d883d0166123c5f740b587220e0c40740b380f616540758be90432197c32d85550d162fb41588293052a0a6c5f3883909ba10dc3eb8b1709a613dc28480c707520e441c1806112b22fac510805511ae014c65580b5016603f2063c3e50a82295a03dca5317da166c4ed8bef03ee2fa403d876b01d60ac414982170ee21f5c7ef8e670efe2f9c7e78f8d205220e441e8b971262141417885f1177a042420d841d082a2fac7ad89e307ce3cb47b58f1d07f622e458b86a70fe61d0c51b8ae900d205dc36b82e103d207cc73f895b0db20b6427b81fb03f239dc11b8e71095e14a425887830f0e3a1c18c407b81d6166c5f48be70562276c5f784dd03ee20e44138833107a0a6414d829504da197c32d8bed060a2e5c2ed89310a362fac5de8bb916ee2dcc146867d1172071c46d8771018e28a445c828d17de2e5c5dc82b111b60f543b880ab179e038456982d700d20b2c03d83ad0c7e03345888b250b0617ac34240cd8e8624fc4a281c31466102a063c0ab01c230a427382cb011e107420a86e911922ca431b871504f20bb41e080c701e60f2c06681c11831071e1588bef09ba1f5c1f28b170fe61d0c3a4806902ee1b5c36c81f303f6071c0e08bf30b8a204c21c80a9011e0382374c6e91292102c36181c31a1e0c3a21cc26f087231324edca41107220f4453cbe716f6176c5f641f79072199433383d7114e2fb20edc1f702b6076a2e2cbef05d217124e6cbe5057e018436c49c397de1b0457c87e4933b2fc458b83588dd72fb445286ea9337294c58b8ae0829305340a4897f94a62c5c4e1453b843614ea23fc47f03d125c651c8bee92632e5c5c58c9716c9247e5958c8f1f0514ee29d8b64848b17dc12247ef8e161fba208c8e9082123d64b98a4911e924765f782790b82346a48cc54f0a922672467c897123d003e008800f00d21b7c4ac46dd978a0b54467436f97d6198c50888470c6a0dbc36e40c7818e03cc22f4909857e019c0fa48f797de13742d948c397ca140c4e648679a0e247242cc51b0ba9129625287fe903713fc42f45658aca2fc45d28bec8f8b17ac4248690823301a4159811886230c4471e82d905b6385461e8e3e8d731e8c35c45d98f8a1762409cba117dd1ffe46b8b328cb32f1432c40b5816a2faa168c34b05a11fce20d8627165e128a1a5c34b19b91f9e1a58cee8fa3058c64e4403829a100a08ac15902291e165178d1c8e8305245d6473b99fa2fba38dcccd17c91c565388be48e23290c679460b92de182a335c7151945109e2138bea866b0cd45f540b1964e02c2311c17f0f0914ae4b8852a8ad725cc2b545db96da32ec5b343938e220e4a04bc2bd012d163619c87d08ae325fc65a452d96ee216220fca29083d14a64338f7a8a4f164c1958c688a0b05340ac8b970ae10076011801d1251009601480251251130638186048973153c5be866b17d6317c61a4491918a24c2247cb171555045e3368116891719b45b5448995fe1c0c2b64471949233da22bc623143d0dbe082836e87130a8c2ba42fd83e233fc60042c787121c6a084c10917cd043659081a08213043457f89891316042416382fd17de1b044c943c78336331217ec9851ffe042408680e905fa2bfc4c4898b058e263468685eb10a61cec1388c170e6a1de43ba87f5164217dc00481a91a16253c317866d10b217e41e38b570eb50f1e0848b211312262c16381a116ba1d6a17ec10d021226244c5897317d626345f4811504e2178c1418c1715fe0b1c7ff859b10a61cd42a2874b0e822eb41cc84571a063ffc2cd833d05d2276a086c2fd029604244c4898b12e6263465d898517d20b1c1468a5f078e2f9c36487a91ffe0b0c46b8b2117d6166c15980e90fea11c47ff898517d2042417e898912e626344c5814b051a0f1c5f387a90fea03a4159859b0d920b0c46b8b2117d62f1459f82650516193c10b885b05361dc446183ef186e0fcc31781b7021a1b0c5f784dd1a1d11c65558aed17de2c045dc842f0b66122442384710156085c1498251167a0a6c14a82cb011e302c16b8627082a30dc6878821180d11c65f7842f01d2166c3b888c309a630dc1508c0b003209bc17484710f9912265f7842f0b661fd4074859b0586099432782170ee2230c1f78c371a3e0a846158c0b05d20064681447188e21482222c41b14c50f1e5908b8117e10bf668981091312262c5f4898512e62fac4c682711ffe1fd40748fff0b3617dc14188d70bc21fcc17e82ae87772fc42478c3309150bf619e88c3005e09142948bf1088a0bf2102c59b16a504c64358008823710dc244409b95fe17ac04d41099ffe26344c287f5021104561a08aff1a1904265f28be9131632ec4c689891ffe235c68a811b056204c41028bb5077604247ff859b0ee6018407488c517ce))) (q (q (ReplayFast.packedGroup 6 0x29c673b823694cf0cac2e64a63808a0cb45f94a57830a0b82523ce771ce61aa233dcbc5149219ea522c125012a042a2b3c267003a2f742b34a4380161e0c7338e74947f002c73b878283b713ac0ed4a3990762fc250fc00b0f06399c73a4a0597e210bc3a949f597da22e416349e792e62fb20b8c1710ed9277e5f3863515110b0646484c30ad90a9e0a18be517d20b040ba82a700ea1702152c94f0d2a0a924b8c41b12e1276e4ef81af038d264e38689928daf1b5c53c49d38bd62d2245bc8e9116d269e0c789d29327196c32f8b17178a0f5c46b8aff15d9261e400894a89671704259899c91970874463451797da22e452c88cb11a62fac3be81b38c9606ca210c11d0c4e2a5a162c2c50842145a4bcc59719e114de1f6853707d125c60338bce8b0316041fd83ea8d5f2c6c61f86af0c39133e6808bee814f016c267408f811e029c1c2821716790d1e2b1834692cf03441598b3092b32f1c4bc420b97ca082c45747e397ca0ac410c87e2915f2f9415f88ae926f17a439a464b8c9624fa0ccc5e703321a1248dc2d5076122f62f581b4914f242c5f241fd97ca07f40f7483d81d6198c143447388e611a241dcbe500ce144c37d483997d625cc4304605947e18123f4ca2116e90f6e1d983db165217d43f4481387960f140fe47f585b22ba417047f38656164c26942d397e205b424b82d28fe32314450826e8fc72f945f48bf10a0601da2cfc3490b3e0aa23e0c18110391ee619b85ce8f5f2f0c3dc479992e62e121dfca210d21021e043807f077d1e4e5f5805500a616ea1bbc56506ed1dae2008321184116f6524861089ff2f9471486d50ded128e11b8abe86db01a41b684a2815f02b405742ad855a2de2279c4f309fe2fea1c4c5bd0aa503161c4852880ef2f945f886930856031403b457f8afe3dea3a9cbf105ee12541dd47398f261e644fe8f348e6f2ba41bd473391ae30da38ac8d710e91c1e033841b15311bee5f2817514e516a65f78899153616a237bce331549035e4f4840101ad16a62d48bee8deb309c2f946f1931a26143fa4155886a0552374c431168d169652985a48db303a40788be6880b101463246cd85560272348c5eb17111a2e7458e9e896f2bfc25b46778ba6322a339cf2d0d4e2baa338c14519c90b2e5ee82ca88ff18d4348447d88fa11fa328c78d03e101de5f4817519fe284c65f807702d5092e5f48175197e092c2b28b648aa3211c2a8464b832e252231fc6b711790b961b882e483ff07fc4e745178a2e0d1a2f8c8c915c1175e60b84708b8b01a4464876503d116a63788c850de9168e360873c8b1f399c654457f93ce3df22b3cc310d5e2ac22b0cb73171e221a0afca2102bd155652c88b50f5d1546317868e8a571fc4291cb050d82264a285cb730af5142616a89a482cf1bec1d5415582aa059a283cb1b1222269c49444f789b6263a258c54f0a92176a256c4db0a16134a1e7cbeb0a960f3c1db448f8e0e343223bc3d71261114626d805509a511262f5873285a308ec733855315d2249c1238be70b460b441338ab1000a24a2212c425199501360268986887315fc16a41e397d205d42f6416582aa05920efc1df03c5102e13889c10cd5083e71f8e3d1d263a541338821041d0f9602986c314ce19445f741e383c61832180c26706010f565f280610e350f061988958875b235c39c439187061f0218cc97317d90c162f5896686032ac45f48003186209e217fc2b50a0e163a178c973148a2faa16bca550a55036606c804504a9020e5f281f1182607ca03ac07501060932165c911181a24a2153cbe50a2205d45c942958e1a1c0c5fa8be4851b1c0c3868be505620a42136c29d0b5107de580847683bb09c44598c1c81e7292407941c78ac22fb20e0cbe5164219da0d5c70304921cda0a3c575000614a2097cbe716fa18d43ad40b7816e04bc0a38bfa82d70bf40b5827882a7166c371876b042e1dc451e411b97de0bb424a8464821f23143664101867e0062035c06b17ca196c32f883d0ffd03ce5bd85da80d701ac5f440a5811e029437b40e18b662472064c33f0bad031e1958cd2816b0cac0ee40b3960a25c203dc4e10652263a035c07b17e220f403582810432085410b8be70ee21f5c5f780b314922b3a059c219107220f40d5865f0c96229a035c59b016620e441e8be70cbe196c07980b500f62fc4075866305860ac4149829505362f9c06381750a0620e441e84dd0eda10bc3eb8771146a02ac070885f153e2fb42b28a470ab2148c4b98b7b03fa2fec2d5852117d6159c064806a816b01ec5f880eb0cc60b0c1588293052a0a6c5f380c7016605d42818839107a02d421e8bef189a1f5c3b88a3501562d940708565126d03ce5f78b7b0c96176c5f640c7816601ec5f88175107a26340638bef0eda166c3eb8be7146a0c2c5f5807d867e0dc2024c1fb00b6049c02484ad00f9031e059898d016b20f45f38acf0cbe196c32540b380f62fc441c88270b2a110c5f380b307060e3c5f5863516fa1b9c36181530ee202d468240b380f62fc407585950d160b0c1588293052a0a6c281844302ea157c242869315461fd45a3810f018e10540708cdf185202ac19e833f07e60bfc21c80b2818f05d4158850310be2e9c2118bee81671544224830080f720e441380eb00f616545f482b104320a4c14d82950d16) (ReplayFast.packedGroup 6 0xc8e21b83228a2f165c2d544cb8d2e18bc34244ab8ee21f5a248cbed007a2fc4221859317d2157c10c839118a62faa201c84519b50f965f387a713bd0b1e45e8538807b2fb44c48be9162e155446988b514b21d3c1638bef0ae22fac2a4838301d210dc01e859300022fb45cb83e5172e2c5c5f784370b26100c0f286e90e85100e5cb8b170b2626744b4894b0da2100a1f2c3250366145c313833f1002163c25d8c290b0212442a0853f133a14841f283f30aba12ac1d582ad17f5100e1ea87ce86b328540b342c782a205644e089bb17d900f601e84430b260b1c5f4855f043215c44498beb07222fba192c95b17d90b1e5f689890e8100f60a68159058e2f9401e42c7858e146c5f642c7916a2964474874e807b2fa42c98a8b132608d411888b514b22ca42c985710806222c5f5838317da00f4273832514520ff4368827b109222f201ecb2917da0b1c01e832506b21b4426549fd84de0dc45ce49bb912619224bdca2113751fce27087f290f3324443c85e793fa3cc22f0c41b12f515de5f38beb0c6a2df42f385e1037d0a2642d88450511057e2bb815f04e10ec610d821907622f9a4edc8c916422f9415f817500b607a2171c6c30d822fbc2a482e288932c1422449d185aa1faa4d8c6ff0df5261e5418c0e83cf079c5528c0917661cda2d5c0e9056e0a1a175c5ab05d51f4673387d11cfe27b24c1cb5b1989181614a860492b728bc0d943bd8bd20ef2493c59b09d923761dc892913d9236659581471f0122de28d8930851b2314146455393da1b142a9470597e214041dd46d397d62e1c38242498da60922457c7c1046d229e4298304911b197431548858bd6285448b446788ce312c2314185830a2a946048bb319291dfe3bf8bea901f17644fc86d5114e38523bfc89d170e17f440744f78efe13da43ec4530f821e0c11b8ace83c7078c5f848799e8e3162421cf4718cd1fd67a28c668e7328ec39c47e394763cda1a2ce9d06891f4674e887886230c4473a47c3862239da005c31100150b6616c8e748f830b6473b445385b2002a11dc23b08a5154e11d85528bb308ec73941e795d2079a170cae905c106160c281e682a703440a940f982fa03e22c7cc55130d01de03b8be886970d2c2c7416b82d62f92256c7c30bb10b9600b82e486470c8c256400f865a003a1b7c36f17cd077644281dc897312e45f7476d869632a23b1c6ff10c6210c41f42a5943a0a923a3c9db17d91b5e52d86d68e83295445b46d98fc62fa2310c59b0db10bc64c282f0816702cc5f7432594f22fc206cc32501b107de26d81f6880705743e8414b8296100a160c8db05810db64ba8620866303941988018820323241b640e781ce040229dca610a750b5e46f82d68e2305343a04115829e0452335c8d90cd514d60b187c086f720ec5f8430397ba113a123c8dd13061c420b3c8d513a103e612486bb0e7900f601e8bec80f703e403d8be502ce29845248a5317de2fc426d8503018d059e03d82470e1a059a123c24700f6059a123cbe901f201ec181895b048e38ac1888e77147e08dc6538a97065623241bd8b7b17de136c669842f0c722fc21bdc30312b62f947338e71178a1e9c7158e7f1d0e3a6c2b3853506f638542e885db17d90c0e6d08184848f01ec7158311147e291c1238ca681f301ec715831117ca03e43d38a431d4e0c0c55f80d1062229c473f8be91396399c14c8e751c2a3a2c16d8e9f074338cc2b38aa481f303e403d870d02cd09a6386829509fa340c496838104d1059e7538e2b0622368450f81850606256c55f8e77046d03e603d8e2b062203e47538da1030a256c51f8e7706062afc11b40f995fe2f1442985eb00f638ac1888be51b420adc0c2895b147e03e471583111b4206144ad8e77046d03e61aa83450ec629845248a5314be28d45f78bf111ae1a0428a8be902ea2fb407c8be502ea146c3f785c481f31fd407c82150eda059a07cca6314a62fc45f481751cfe2f1457f88d70a2a29245f78a61056e214c2f580f905ce1d1c246887513a503e65f48a5317e228d406888c504de0a1405583a106ee1ff444380690d0603e427a48758a9e23ea3a3c49517aa1d1a3facbe510fa22ba3b1cbc50f8d1bb632987ca89ef1e0c54d40df91ae1faa05ac29909f901ee22e859b1556331c5558a6108ba0cac5298bf114922fbc27b807b1b42061417084ff146a1fd203dc0d101e22aac530807b0ed611741958a5317e229245f784f715ae02d44c6840114ce189c5f684a51c520c4447e8b211b42061417084ff147e39dc11b83551cfe0d1473384571ce221d4743888d1d3501ee5558ad100f6385406f8aab15a2298437f87a71792294c52f8a4914ba2bfc5f88bef15421fec3b186ed065613da06fc7f5124e36840c2407b81a20a644d88c9913962f2437f829914c2294c52f8a5d15fe2fc406f87fb0ec62fa43768215042e01ea568c45d15562b4457f8ad70e32285459086630e2e2f0c5768a5f0906281c5178bec95a31fd427f82e11b4206123fac7f51d4e28fc73b8303157e08da567cabf06052aae733845d16422aac37f8a9695571dfc75387f51cea1e0c1818abf17d208dc1028e15124e36840c24a9b89460c0a544c70315112a665f48381070a2fc41b887ed118a05cc2f64a8995fe2a2254bcbc503412a265e188e115c529ce5308a490ca5)) (q (ReplayFast.packedGroup 6 0x2fa415f80d308922fbc5f884310abe05e42f08b31075d05e65f485d111ae2fa45f881750abe11245f78431057e04845f688450e1a2bfc5e285150d2610ac242849711760e2c04d81150bd61cd40bc80690ea21b7c3d1417981a610c415f871106fa133c2e0800300b600841d2811d015a05e2267c2a11962189c52843af97e2144c46941ad876621420c7c3b30e8a063c460414989ba1dc44c74121829225e45f5407981a62fac0928095024201e44f2414994ca2fac2cb838307fa2fb40d68149075e0fba0adcbef02b6273424b84cf04dd29962248bef17d62fa40b48bf093df254c33c457d9ef63df42ba89ef0af922c64588f5e94a3235c1d9855c949b2324460435b89d60d6a0d6c627145e06b24ddc5750f1226ea48ccf1d12310c1664a83051c5511265f684490c49103e4a985f9081e18bc0bd4a478ab23352224c4490ba22fa2521c56519720eea224c8450e1a1122024c2bf0091286646d88d507dd0b2e48882cb02fe113a10fcbe902ea087a4e4c1ef03e62324671409394ea024c13c41a383461cc24d6c6d7081526562e0867882df085421a816e92b310cc3f688c506ed065e0ba88d7110e2e545c789c7139210244a3819712911f6e1908afa8313211c38882bd0311162e32d882c8abb23044a388bb12b10b162c5855d05891f3e5be8c9a814f1a74053440f97de1f6c3e783b2878301841e0426d89b21534207826c8e171c2c5594991823609e2063c4db018d25d651b87c492df3c7479686a714312466790867291631ecc1a54843980a035461f869d1751174e4888bdd0ba5179e3fa85e710851a766da869d1b6516a651085a902091d3638b8b21151915be38b856e8e93016c28647439e5a32843a641e5928a1d243a181e5120505a62cb88b0805300a40b4824d04ba1d6a48ac70d146a2042476c06111891b7638886dc9023297c16a85c715651ce65f88bef0ab63f3c7968fff0e7232843a6846d15810d2e7918f311499076e14c804f03b50b46168834a8fe73a5429a8e9285a32f7416847e997d60e940e647a3841617023b2cbf116d610f42b284848e9b1a9c64846258f4e29e22e9cbcd125116f631e862519a116ee5e285bc845b3a4c5d4822d0041155e4f68b1b01a914fe28184430fe5062e2ab853e8313062c0c4883e88ff10c41c841cd8c5a25d41cb41918e9a1f9466240758292299c0348be90abe05d40c880eb0cbe196c15f807508fe01a40c88a6717d205d415f865b0cbe073457b85d311ae2f1421189a503d107365f4821914ce10c4034819101d62fa40ba855f057e01d45f6865b0cbe0524423839117d618d45108b7d12e6265421385bb112228dc60882fb0f921ac40e68811000617b42e088c90a0632bc232447f97de25bc2e9819714ca140c48a84430909065e03488c90eca07a20c8c7a717d2065c5f58a2103222fb45f58a210c6a211c23f419794ce01a44588bef0846065a3acc4fb016d16a63f48891146d05260a4856b17d911fe4b98a46829305245f6419782ea0ac45da8ad503d105265f48beb0f4e264c5338383108e086452980e902920ac4533855f057a01a43d18c3b03161d6418f847d172e246429f414991622fbc5bd819711622fbc07483830612294446d8bc508fe0524535419792de2bdc2e889910b52215c0cb48b18862290a436cb9717c109665be89731359001e12c8006900b31e43e846898baa235c4c5886c8b5328a41fe86890b51065e46b88ed0b5221a420f81968b5316a4458862f100929e65e280f294e32c0c39a4a678c722fc2436cbc514a614144bf4197832e21b252dc21913f1163e73f858e94ab2fc445c8b170e920794186443f8b1a10fa525ca57115e0d144858e150bb223624fcc2b101d20a4a12fc7a71792097a1a2c9f906891e8e3d1871d18751b7e0698022893b1b7c4b8826e88ef2fc423b849d03ae146a2fecbeb1442014c2fe8994948f2df46124a43870615245a34a3f802e00544f48c028ec3014c1778866857b0af431c8bf10ec201a45da8be8922f28744a78916947728a41fe82c6854b28b41524a1f8cc6287a15ec76100d218e45f888d71196232415e81e902ea2fa22a0cbeb12e6150250fcbc900bd232e3868aff178a2b92315c971119503f607e837d0c550fae63e83ea93b7020407048f98a961482469c8f90af11f4e0e2850c82470c9c3e9407597d202a403a81228a0f329428343459cfe3a1c4698344937726ec2ba4567980a159c3e8484b9cfe212c5f447e39e421f8a283c1ed0d0d06564fc85070bb1063e0ca818f0e69163e4fc858e938327e463c49bb8f1615fa09bc195031e1cc209ac5c1026e04d24b7c6c1075521e651a87c68fc71f8c43c48bd8d762f5a425ce67109622f24adc48f04e1236673f8e8717d2324c1a2856711a7399c4f648bd8fa2159c602488b961a2bcc57244498d82112223fcb17161506460c8818f08fd20063608cd68d13064434447cf8d7e1d32053cda1030a399c7388e8717ce0b446448c3f1751008e05481250245008601180210716034c0534741962e1d023a7c8d31375017e4c28358806b00d402f84bc88eb2c0423a474193b62fc2374cbe9057e32f2318c38307f2292a2f4c8d91fa5163e74387d08b0317a44d0457192de13121adc2ef06b515565f8850114090e561ca8be88a8318c45f54539963624a223fc84708fd) (ReplayFast.packedGroup 6 0x13e2151c2a3117606ca3d1c9851786294c498478f9e421d0c79886710f073d7c3538a868ecf2bfc30847658f3e19322bfcf6f154e0d741a7858a897321342bf84b90f1e24da351c40f10f60aa45aa86a28ea3086c4628cd9110d0f1670a8da11929082671e8e3f163e24a410483c487bf27644ee83df08491d061808b5881a32edc068473981aa27b2362c9e9157519de36281e6878f216c14c83c6874339fc45783a10d15154e1e282788a7327b429c855288c7235c42e846289c7235c4784463868219da194c50306522fda068ca0f10aa1bba04fc5970042034415b809f17d103065f885c11986169c0608462882f1a9c3fa43cb8d4e1e72095c0d1082e04ac18b41a3833a068a182ce151b420c121e2c3c507962fea1e8c3c509c50f267bd8f7d07920f4444445e995fe06aa254cfe117e23fdc7fc8fef1fe2243c7f284a90bd11c2e7ad8beb165a33ac7bd8f7d07a619041e688dd06991c1e40a88cc8bcf179c326c42d0c991bb65c7879885d72fbc27582ea8bc32fbc27587d30dda1432069c0d30bc119e60a386788dc3204c49140218042287c5f6448b89de122a2e1cbef17d60bbc1b8826f05da020467085c28c571ad45eb44699ed619c209ac7b50c5502665f782ef08d2026409a8b908dbf17bc39a46c58d8a1bda2c3c7bd0b0d10963b386bb084a2f5a36bcbd70e6a1ad42f1851a8d573f4c1ab8453125e15de20785768b0b1ed443d840f16aa22ac2c246a391561762326c87b0c9900ae01587bd08ce156c7ef4679965a191c7e9892e8ce73cb4353879a803b3c7411b8e71157e25bc21f8671085a3d7c3da8673081e3c841548805044a007401286470a522dfa338c43f1ede10b4215864d8f6a2d54315c40f11560aa42eccff7099d17462168b550b171ed44558587881e16167fb85778692133e3238224897315d44dd88bc86a73e041a944959c6630221abc3570f6d11d61ab8fe888cf2aa43db445395523fa2224cf751f0d10fe7b987ac88573dcc7c3442188a61e0a005c00b0f05103e814864c87ef40a43554225a05208921c5c40f17dd0df61fc8a3a86db276c5f54083810627221b1c565130d0606638857681f3060407c433b8f4a162a0cac185032907360e68bea85cb212c5f3427790a62002136c4dd08e90436381810c84c325ec5f5425b80220b92126cb7b097108ee2c3826c8467197c38541238702048a105c33b00b107ae4be888c8313062411d41978dae2fc20a5c8ef029506260f385d8825b3a5413385f9132903265f58081011e228a03ac2ed04f1012669083b68053290c24640218c722fa415f80d308922fbc5f88175004200a42f0897119d2144c383858d0b821fb424687530466064a014c029004231cc4aa8be90e82016c5f8804903f60afc3d38bed11ae211c03a8bc50a1a1c5c3f58a35107d01d615e88c080532fa45f88175057e034c03a8bc50f4e11245f78bed005210bc2818189004200a4064812d17d106265f5879912e62df42b287690eca2e6c35188bb0416330a096c29902a500a65f88be9057e01d45e287a717da00a44b98b7d061618d451a852d0312065c40f8c6a805300845f48bf10892034c3d38bed17d60ff414c88d702ea2f143868aff08ba145409689cf024a02540e7810a80432fa45f8817501a611245f78029058610bc28180210bc233a420d80cf140a0cdc1d78279062e2fac24d85590b0a04a4101890880432fc4014884517d201d42248bef00422fac281842f0e1a05d415f80d30b360c0c1d584b70d861f743b88a3d07aa0184495402197e2140c2248bef085e1c344228175057e034c5e287a717da1e644b98b7d061615943b48b9b0d461d9455e8cd51176125c1c5820b0b82000c010805b015a12f431384cd074a0c1c0f5420b9962008c3138ce282cb217c523411b91ae2bfc47e83bd118500a60148be917e2117441d410382ca0e2a014c075178a1e9c5f6802917d61e644b98b7d061618d451a87e1057a24542c589bd072d00a64228be917e205d415f80d300ea2f143d3844917de2fb4105879912e62df41858c450aca18d451a87e1057a24542c5836d015a00841268277005204bc3708c9b04c2096c131825d14460014242811b073e040c28883f709c50c0e1c2893c85db27a44fe420b9ed6082a16bca6112b21fb4352893c8417368452b8e15030a22bc38688451cfe2fa45f88175057e034c03a8bc50f4e40a42248bed15fe235c22e86810f8e2b0c1d581150bd614b40c4888b0a2a38ac58e8a61146a1b0c39a82d50a3632543f082290416115c15e857f05da0d145ee85d305ae113a176c8d70d4e3d6c7968fff1b42295c22987c10f062fc40ba8bef0ab60afc0698f8d1f9e0d5439c879b08da1e7c216836315522d547c28f7312de399c7388e87059612542e08bd519623224313830313d90b5e3138cb085972fc45f7848d10ea119a0d6c09d145a0b2c24a867882f310bc063c503018d05164648c5a825b2fbc57f8515028a19c40f785c105da07440e2845f09ca29842584127962e26ca090caff1031040e46b81ad04f503f6093805b084101d6069812108922fbc5f68be9057e05e416b80750836019c08e8c570c6a288408180fd0c5610fc60f40fd822a25d203acbe90ba22fb40bc88b9162e235c09082d70b2e045431a8a2100ea28dc3e28711127e04b460880fc82f3))))) (q (q (q (ReplayFast.packedGroup 6 0x340768be880932fb404f8049172e0b7c57f802101ba027c2d08be906522fd4158804917da22044368beb07fa1e8c7c68b97162e22e446b8045053a2da45bd8fcf00ca2bfc5f4804917da027c01080dd0b4222044368beb0f4603fc4b184ae81ff2fa404f8bed0092008406e85a111021e8c4368beb07fa0ca414e8bed013e008406e85a1110221b47ad8e1505b60ac473382d908423a9c3d18beb17ea2c5c45c88d7008a3c741a886a71e5a1e6c236855b15fe13f442d83291f1a2e5c5b48b7b1f9e03fc7ff845d1c56041a032c39914aa05dc16088c718fe0fa43be825500ca0da44fa888f0bde07a411e81aa85bf25744c5898906820b7a180cb9712ba26244c5834105bf2c5c0d042c19c2a0b6c73382d9084200847538f1d06a21a9c1588beb1eb603745f68f2d03661e6c313877d08da32c407e8771149e3ffc22e8e2b020d0a7657f8387131626241f383410ee2049a083ce7f1cce00841588f5b1ed6385416d809f1d4e368407e8185115e2afc4b7843f085a325417289191ebe3dbc22481071ed62fb4596870b186214a2083cb550d5503fe2d0850315be02ea022c0dd0f4a24b4462804500c21ab205ec7bd0b0e103c7f78ff1069212d433c8224817703745f68771147a1df403080ff036501265f6809f00422fc40248b7d12e62fa415881750582385416d802101ba2fb40248be91cce0b644b98b7d17e216844408bf509fa0ca405d8f59020e008404f8bed009203745f48bf10b420ca42008bc317ea24b41f384fd052e0a745be8973110223ec5f08a6304de02f43b487570a220fd442f4107884e041c46b84e3013e0eb47e78aff17da2fa45be8bf112e623ec5e18f8d0042168435b855b1fc23dac75380d9159a2b7c66a888309321d12160c6f50bb62dbc53f84290436308c292825b8b8e2e644648b21090a0bf2083c09f0a261d44008831a81b3385416d84211e3a0d443538f2d0f3611b43cf842d17d23ffc22e85871c5622ac1d08b55157e25bc43d40c1813e036428987508177027c5f68049004203742d0888117c22e3c05d802117d203742d0832917861e94531826e81772bfc1d683fd17da2fa45be8bf112e6008406e85a1110223ec19484fd17622eec5e18e6702ea1adc2ad8fe11ed6138c03d8acd15be33543b88aa311060f9c4c78ba3147a1df41cf845b06ce015c38a82a1018101ee353809f075a3f3c70a82db05b210840108ea71e3a0d4457f8f8d17d20ac473f8fff08ba38ac16f83a101923cb455f8e710f362a4c743879d0f3e10b42c388ab16aa21ec3fa8919180a3a4c74a87f310421852024cbf117da027c57f804917862614470895d134a15945f88be902ea1214246802105622fac1fe80dd021a17c467f859b1986220419480951a4212c43b883b708b2263a024cbed0092008406e85a100f60ca45f4407b80f6008406e85a117d60ff47ad8be909fa02ec3b889a90702041c63d40bb8042168427e885b0562399c5f8817511ae22045d88bbb1f1a2bfc5f68fff08ba0b7c05d8f1d00423a9c70a82db05b210841a886a71e5a1e6c2368e2b17e2027c5d88bbb0b42156c7f08f6b17da2dec5b98fcf019208dc7388abf12de10fc216858711562d5443d842b1ef63df47b783cd13d63d7c1808e7f13aa246205dc25b070e262c4c483e709ce0d042b682c111061b5c2e289cf19fe07a43ca8031089e09bc15080bb09660eea12dcf1d00423a9c70a82db1cce0b6421083510d4e3cb43cd846d1c56216c5f881750562156c7f08f6b17da027c5b488fb07422e3c12d8abf01921e7c4b7887b16aa0d7c2c388ab17063f3c5968f6f1ebe246418282e480932fa45f8817500420ac457f8beb07fa037446b810d134a33fc2f8859b11020ca4258877107ce263c3528565153e12146618459012a012236fc98b13121ace60b89be8637144c0ba82b115fe037467d88c704de09544b085ef0e061dec18d45f1821a0ac45f8817515fe235c4d28cff03d22fac04f861117321c3c384851b12ba15940f18813042a0ba4030826e895f144c06e82b102ea2fd427e832905be33ec462885b118e1c0c3bd86df04a90ca610a8bf485bf258463f425b90462fc41e983c90a2203d667f84b30919032657f8e1505b61bdc71e8e3f04fa17ac3cb88a9009501ee5f583fd17e22fb404f80210b6e2fa4158817500f62f0c4c2895d0aca032410a8c23102903265f583fd17e20ca440a407b97da1edc40087b71f1a2fc45f4817505622fac06e8bed0aca208c3e280010022005c193825b07021e9416f86b313c616442c4807b04361eac3d48525114a0d042e38ac70be20bf203dcfff1e5a39fc70a82db0042399c16c809f17d601ec1fe8f5b17e2156c7f08f6b17da3a9c07985db09621d9c7e7840d01921c0c10480f51c5612bc37b83a11ce22afc7438673180a11b43a186711ebe0d2c1dc89ed1b4232523e2cbe90f6e00841588819042a308c2b287c50fa52066531826e9003027c4ae898913160d0406e8beb070e278c400481591d6204c5cc43298b360ca2409cbeb17e22324590848d19fe17040f18d21012a086c25883b690032bfc30847d391ae2e623e2cbf102ea23245908a7503c51ede01080dd17d22fac2d08bf50f4a298c46247ad978626144ae47a58022005c1938a3c8ecb32443b245b780a60bbc5f786c116f616da27cc3710606) (q (ReplayFast.packedGroup 6 0x8d40498af9149200845f480ff04361eac5e088e3184603f207fc00d17de027c5bd80931492176c5f640fd868221bc0c3829e81970d0430840c1812600345f7809f14921f6410d895d0aca00845f482b117e205d429282530f521eac611825a81272fc40658bed001a2fbc18c83ad004203742d08b7b01262fa40608bf481972f0c5f583fd0042168406e8bf1001a2fbc57c8bed01262fa442b8bf5042e0e0425740c795f20a2c04c89ab034e0d0204cc3c70515024e01085a101ba22040068bef16f62be452486c10fca1bcc5f484fd10b60f1c6628adb159604dc0d188c0811b0d040d040859fa63fdc39583f700cb0d84112859e80b716842cd8c2d15c61c3c3848980806b214c25b40338b3616845cc40239b423252009ce1503ce0b6c3e08237157e32847b58fff08ba19c400b8e2b11610036010800d14a62fa40098bf10a261d4c0ba82b101ba034c4b38bdf025624241d782790ac6156411f820311120a4200bcf6b17da00944888213028e1d9200acf2d1ed61e3a009c02101ba2fa4158809f001a294c5f88cc717da2bfc46b80150b36275c2818ac915b22204194828b042e216c3b8801316fa25cc29e821116d623ec5ca876919aa22ec24c818f0c66109c166877d0bf22522009c015001a294c5f880210b3603745f4832913ae085c3b8898f09aa1a9c70a82db0562399c16c8ea717da004c27b8237157e19cc79680c71e3a2a4c3ce8ad90516216c08d8e711cfe3a1c7b58beb1eb6324421f80210b36275c04f8a5317e2156c5248fcf1fc2331c7b58bed1d4e08b41618c050792246443d8f5f069e3dbc3da835d11563fdc1fb82a9044a0d843958fd3165a3e345c6805e802b39fc3538e1505b6008473382d91d4e027c5f6800d002613dc11b8abf0ce63cb45298bf10ab629247e78fe1198e3ffc23c8e2b078a0b94650879d002a25cc4c28f8d046e2afc7ad874317d63cb407f4015813e0034663847911ae2bfc5298bf117d205d41588bed002a2df429e80171eb200d431687ab059a2dac47d8b950bf2016c46485110a2a230403481f300ca008415880dd118201a40118bf102ea208c18183fd14c602145f88a2f129222ec09180330ead02161348589010a298c15880dd0c4e13e425e82150252098c4524085929222ec45681230eae23142e088a500062072032c8350e421c945e8405b97e233fc246848504ba318c2e0403587fa0034663853d16fa11e446b8aff14a62fc45f481750562297406e8bed05aa0d0414185e30a2a1a0444589cf19fe2c741ef803500420ac45f880dd043622045a789cb03c616442c481c710b60a5c2ac80ad0e6a08344f986e4806b23ec411848d03c62a642e088c5010a02546588415083a032c174854d0785005e3538e1505b6008473382d91d4e027c5f6800d002613dc11b8abf0ce63cb466384791c560f141728ca10f3a3dac35b879f1ffe294c5f8855b14923f3c7f0874300ca21ec1a787b5081e0aa411286471fee22ac5aa8f8d0cba182a00ac6a71c2a0b6c0108be91cce0b64753809f17da003400984f7046e2afc3398f2d198e11e471583c505ca32843ce8fff1cfe235c57f8a5317e2156c5248fcf1fc23dac5f58f5b0e8610fc03287ab002a232427d85110a2a00d404f87ab00420c0c46b8f2d01ba0ac47338a5317e205d42ad8a491f9e3f846638bed1d4e298c07f8f8d055628bc00b856516722e5402d89070bf2059c0d282cc80b7252446088bb00d2048c3ab8023006607ca01ac9191ebe3dbc224834f0f6a103c15482250c8e3fdc455835d193e3dec7be83d30c820f344f589290e820d3200acf6b0d4e008475382b11cce13dc11b8abf0ce63cb41728ca10f3a3d6c3a1843f11ae2fc40ba855b1f9e3f845f6809f03d233fc034803500420ac45f8817503d201a467f8f5b17d639fc46b8f2d1cce156c7e78fe11ed62fb404f8ea7002a3dec7be83d30a520f34049808d0595005643d834f0f6a103c15482250c8e3fdc4558b5506ba3e347b782ab145e3d7c1a5805b172a2e3c096801516b1016e01082b117e205d40f4806119fe2fac18183fd01ba027c3ef88870b860ca410a85910b120f741f0815503c60a446588099081a156414b83d104f100d600e89191f1a3d7c5178f6f08920d3c3da840f055208943238ff711560d741e980c50b8227ba019cd030b820f7401a40178042298c15880dd013e221c00b803301fa016c45d811d02460f74681401797da28bc53185b70606041c0108a630562037400b8329042a0a342c483dd07c2055414b8cb10aa61032083c26f0d060bb40918095054609e207fcf6b087e2fb4338842d1ebe1ed41a5840f055208943238ff711562d5443d8f7b1efa0f4c1e689eb12521d02032cf6b0d4e385416d802117d20ac473382d91d4e027c5f6800d002613dc11b8abf0ce63cb466384791c560f141728ca10f3a1d0c21f8fff11ae2bfc5298bf102ea156c5248fcf1fc2297416a83410a2a1a0444589cf19fe2c742e28065018a21341de406590f60d3c3da840f055208943238ff711562d5418e8f8c80931b14137401584fa2f740d68b22802738546d08184801b00345f6809f06022bfc0068049050a2fb404f802117e2004c0248be9070a24f2009cbeb16fa25cc2ed8be90852086c15881750dea305c61189a50bba33fc0f1400d8042168402480150026) (ReplayFast.packedGroup 6 0x1d2203dcaff15c6257438486de808b368452b40239fc22fc45f78fcf0ab6162a006c021013e0034011804517da2fa45308b7d172e25cc473886d0436275a022c8d7008a2fac011800d14c2027c0108b171732131c2648be913ae086c5f687a3172e2ef44d44045808a2f0c2d08beb00420ff406e8857070a003415b8ab701122d2a038c8ab017901160118bed11722e5c0108be905622c5c5e180dd0b422fac0068aff008a132425f8adf1352308c27e8329070e01c442d80ba808b2bfc0118bed1172027c5cb802117d20ac45e180dd0b422c5c7c68beb001a298422e81270e1e1c241bf82950652146c10b804516d22dec5f78fcf058229543f6806108f9008e045809f17de2dec0068a6100f6024c01187ab0f52171a049c5db17d9008e5f48bed01162fbc57c800d14c201ec0108bf102ea0ac404f8b7b0d821bcc01185130bb6086c3d58093156e05344c484c7166a25745b785f319fe14941b182f702d5024e530821b0f562adc263886e81172fc4011851300f60034530809f085e317c0458b7d17d205d437a8bed090e25cc45d842914fe23443594091883216441a3408b91ae008c5f48bed17e205d41588beb001a10cc21a842f0a2601ec5308b99126a24ec59089610fda23141b882850122023c04589e5015a13341e689bf13120bf43754023813e008c5be8be900f600345308093013e008c5be8be9001a298403d8bf10dea05d42178c5f15fe235c30889a50e1e1c242438981117629fc46889be81272fbc5628319112a1e042148a7f0b8e031a011c00d14c201ec46b8be9013e03247ad8f2d01261a9c78e80211d4e385416d8aff001a298403d88d717d20ac473382d908420d443cd846d17e226940ba810d03d201a467f8e2b1fc2027c2178c5f0ab63ffc3088b990e1e1c2458e80a1090625740118565092a121c11b88bb157e25bc73f82e512323d7c1558bed1ed628bc5c7843f1ede251c224894f129a254c3048b23018a27b41ae83b9018102860498aff00f600345308bf1085e1844384870f1ffe156c7ad8f2d0d4e3c740108ea71c2a0b6c46b8be90562399c16c842106a21e6c23689a502ea04340f88cff1c563f8404f8f8d17da3dac28d83a112ba2afc2b2896f087e035c10d87ab04a6118c0508fcf0a52193206bc00d17d22bfc03d8a6117e2235c4d282b102ea04340f48beb00c20b5a064cbef0166224c06380f317d9031e010821b0f56308c43740c186be0d343da8641081e0d4c1548b830bb1026665083ca812700840498bef013e2fa403d800d14c22fb4079821b0f561ea461185c710de262442e4093801a2fc45f48beb0606298c3f6407b97e2003403d809317d202645e185a10ed601ea04cc3ad17de10bc21a8433056211744b0849c812701ec0108bc301ba16845f88beb07fa215c1c0838517d20ca418d407b8042168406e8be900f6086c5fa407b8042027c04c8bed178603742d08e670d6e3dac70a8bf1001a024c5f780c70ab610d42178fcf1f1a2ec45dd8fe114c23a9c5f08b8f00f6027c5f68099001a29845f08be917e2024c0648bee80f701ec7ac80d8813303047ad8e1505b6008404f85a117862fc4006809317de031c210855b085e3f3c7968f8d17622eec7f08a611d4e2fb47b5898b13120d0404c8be9178616845f8800d018226340498bef17d610cc21a830301ad026678e8aff0d4e0d443cd846d01322afc11b8da10309031e16d8e6705b1030601080dd0b4222040108fe101263f3c5f88bef0ab600342178fff01822fa404f8bc301ba16847338a6116d22fac7c68bb117763a9c5f68b8f15fe03b438182951c56011406340ed813e2fb47b58e1505b600847f080931f9e2fc45f7855b001a10bc5e185a11cce0b647ad8f8d17622eec5308ea701da036446b8613097103b604f809317e22fbc00680c117d229845b480c982ea0ac45318958818300345f8809317de2dcc2178fff0ab63f3c7f08be91cce030404f80210b422f0c3818e2b01ba0a545f58f8d17622eec7538045018f3dac70a82db05b210847ad8beb1e5a3c7406486a706a208dc738879b157e11b44b7843f085a161c4558b5510f610ac7bd8f7d07a63dbc1e689291ebe24644028da11929030670a82db0042027c5e185a11cce0b64210800d17e2024c5f78aff16e63d6c2ad842f1f9e3cb47c68bb117763f845308ea717da3dac06080210b422fc4006809317de10cc21a8a6301d9030678e86a708ba0d443cd8e2b08da032425180999ffe25bc46b843f0c2610b425c8584812700842d0809301ba2202049c2b716f6008406e85a101820a2c42d89ab15962b6c04c8af916f61b040068a61018e026456d8a6917da192404940c79386331409b81a311822fb2060c02101ba16845bd8af9051626ac33f829e813302641588be88133003457c8a6116f61b0453d802101ba1684145885b135606dc04c88930125026642d88830336226413d40938c520d02006c021001a2fbc04f8a4915f22dec36086f3199e024c5f480dd0132030410d87ab11c6220461180c714fa257411a80fd1781031e019846f04620d02060ca490bb62fb204cc00d17de027c5248af916f61b0437987e501262fa401082b101ba1684440828b0132216c56d8acb198a04dc0d180c117da2e5c17888868183251445a8a81018e221a049c00d17de2dec3608ccf0182))) (q (q (ReplayFast.packedGroup 6 0x2f9c0b58bed020a157c0d681cf08fe2fba0e7c8d717da1e9c53b874f14921c7c38e82fb146e146c40f82b1015a092a0d6c8d7108e2fac0af81990c6a288454789e716fa2fbc4a985a9134e10c42ae8a5f039d06665f58a210a8106065f88a5314a905ae5f48c6e82bf2fac31a816a822f214c2f58a15034a18d4479815e820b06b45f3811717d206645f6856b17e21e9c5be89e7151e211c510863501d205a419a889103c61c5c20d83e5037e326c0c08105059e1a144198a37062e076a0f1c83b17e106665f381171442279c31a8bef16c206b44238bed17de22745108635094206641d241db83861d7209ccbef0272229c5f8883a839f0e5c53789b516e106b66378be88347225c12c415f822a17ac57f815e82ab17ac34885e8822f068c2c98be91516068c19b8beb0706164c20d8c1502aa2fa45f388470cfa045c0d1859317d62f9c0aa8be9066e0e0c4538c5105fe03a408f82ad035a2fc412f8bec822f2fbc2dc87a717da157c38b8c510de22fc441f886310d6294c470852d161e045c5158a06835b110c4d7818b09ad05560d18beb0b262f943b9815517d9062e2a1818a83570d0429141a791ae2fe20d2c62909a1068e0d18be90b2e2a2a0d1cbeb0e1a068c46b8a7683472fbc5f4816917e2294c58b86ca8343190c48f41878d8e11220c2cf6b087d05ae5f589e704c1059e3f9861c82ab287c092412795fe049a0a2c627083606ca0a0cb1b0ba504fe3dd898b16c904f657f88d7173226fc468889119e904ee5c78b6a80db3f3c0368bee826f0ba44af82dc814728845e285eb10921c343e3843911ae232c57f80a2823f105408f41358bd62102099c8e115fe2212039c5a1178601ca05ecf6b17da3f7c5f88f6f089202f2096c41b0fb504ae34e80d482530b6421040799b6a36cc30e869f00f1049619b8122817b3f3c5aa88ab085a2fbc2e880bd02fa2f62091c0e90836126a08fc3f307e10176083805d04f1046e21f85d1009e18fc43d41078266047a07fc56914e22ff207ecc17091103de0748630816328cc05840ed86963d7a011cfcf0045035e1d988cf04f502165f78fcf0ab6021200acfe11ed610fc6c6842d002a32244f680d5006f36d46d980d9027604f443d8b55006d031e7e98475018e035c2bb40d9987e1a7406240d79fee16d425440c9964229244758bc3003f2be400f40c788ce1ef42da8fe0818710542e6406587ee3fcc03240c18bee08ca02bcfcf17de2fc47f0855b00ad02ee38c8bc30ffd00ae7e78bef1fa611d44978647044a00ac2cf40a186560c2204fcbf1032e216204acf5b009e3d7c3538a8681272f142ea408b930a1c0450a8bc30ffe19740b340798d4215ca039cf8d0ba1008e3d0802280db1e84596842d0d55008e1a7835d0045015e7ad8014809f3dac21f8f6f08921742024c2e109fd01165aa835f06ae2e0c2078ff7099e167a01bcbf11fc2127c09a40218f8608da006c09f00422fbc5248b7b0116003461785db17d9008601b8a53001a2fa4010808b040a235c58b8b98806f00845f482b1001a0a645048217013e30bc0458bf1006e144c2c68bed118a1fb44b182f917d61da45be897316d500de5f68be917e205d4010800d16a616442c48c2f01160ac414c88d715fe12040368aff11ae2fb4006809f185e022c01b8049054217ac0228b7d12e614f441a8b6b12a2253c1d9870709dd01163538f2d00422fa40068b53090238ac733831100163a9c5f680371e3a0d443cd8e7f0092099c3458abf15261e7404f8c2f011603cc7e78bf10ab63f841028fff12163d6c0228057009d01b65f58b7d12e6314c02d88fb14c201b428a89cf091a32dc0fc81cf054e01cc2028b3a80af3e341f083dd00f101260108be9001a2d4c2408aff11ae2fb45f88175185e022c158804916fa25cc629805b11f6298465b806d0a2901263538f2d00422fa40068b53090238ac733831100163a9c5f680371e3a0d443cd8aff11ae027c617808b01e63f3c5f8855b1fc208147ff85910b12242c7ad846d008a013c7c683e10092298402b81fb03a207145ff406d8e4e1c8c5e8834080af28bc5f4800d00422d4c1f083e309020ac414c8a09042e273c286810111761f3403087f0809f3c7473f83111ed62fb437b83a11ce22afc743896f002a10fc602842d0fe630c43da81470d4501264d284b1139e1b843e5403787fa003414c804f006e02540928b3a806f003402783fd17d200841588299141224b41ad895516a6120457f88d7013e30bc04580f317e205d401b8b7d12e6016c47d8a61012500de006804f07fa2fa401082b105322824496835b12aa0bbc0ed8b5309022bfc46b809f185e022c0798bf102ea00dc006804f07fa2fa401082b105322824496835b12aa076c46b809f185e022c0798bf102ea085c10a8b5301ba26341c083710092015c03482790b8223041bc80c31192028424385650a7500de05d8985006e15940498a610882269403640378a761f7c2f0803705d502ee02783fd125a0d6c17781db09022fc406e83ed01ee028453089a5096201b603689ce8143013c1fe892d06b625542408bf102ea16442c482b1014217842ac8069149a2e9a050cbf102ea208c1fe848105620a64027892d05de0d6c4aa8093012a2cec1e78141027e1b92049cbf1196e05142f0408b80422fa4158800d0b4222fa044c1fb056e) (ReplayFast.packedGroup 6 0x545e18be9002a0acc50a804510a617ac0d2803d17da06640898481107904ae5e1805e82272354159866117e22f940ba8bdb022a0b543d68aff0aca22944d2852504b61bec0308958808b2fb400a803d0f462fb400a804517d204ac09e8a2f11aa198432e81a30b42166c16a8ac70bba0564459811303b904f65e1805e825700545f6812b17ca2fc45f481750562005446a80eb0cc219740d1829105aa16840ed412b9786017a089c8ff0a65011600a812b17d20114089412b97d200f400a8bed0f4628e2022c59b04c900ae5aa835f008a16d4015411391c2285442985eb0e062bfc348811301f219840b54113942a214c2f58a89034a0b52019c11304f5005600a8be90902089a00ecd8d1086201200acea71e3a36341708be51c5619dc3e0842106a2073c79686a70f3600cc7c68199007a29246638a531f9e2fc47f0855b17da2fa400a8e15078a36845ed81951ffe1aa455f8a930f3a00742c485910256235c78e86b709c60efc73f8ab11d0e3dac602879f1e4224642f3412b97d63d6c4b7818508d210b47af87b51232103c15482250c8e3fdc4558b551ed621ec7bd83d301b208243f3401d839e1a9c7538f1d1b1a0b845f28e2b0cee1f0421083511e5a1e6c01e8bed006600541e28e151b4206543548abf15261e745f48bdb1ffe03a42f588d715fe245c4298a5317e206642ad8fe114923f3c663852d1f1a0a5401a868115862c7409e857d1eb625bc0c285d11ed621ea00acbe517d20ac45f68199007a00cc5298bf10ab63f845248fcf198e3a9c78e8d8d05c238ac33b87c108420d440e78f2d0d4e1e6c5308f8d12162824733829b046e39c455f8a930f3a36845ed826501123ffc2c88015003a1a9c78e8d8d05c219dc3e0842106a23cb43cd8237157e2a4c3ce8e71007a1adc73f8e871ed61e7c21687b5081e0aa411286471fee22ac5aa887b0fea2464402812b180900767ad896f08d23d7c48c880501aa2c6c0ec81d517fd00563538f1d1b1a0b8433b87c108420d44796879b046e2afc549879d1ce23f8401e8beb1eb218d4510897312de280473f8e871ed6005400e816701a9073e0198a5317e22fa441d409583923422019c033090202520c6cf5b1e421f8c798878308d103f64298635144225cc33781130e8e09ea04ac26517d1016e58c816101f9015e7ad8f210fc60252019c1cf1f1a3a9c01e8f1d05c22f9471586770f8210841a88bed03c616842cd8fff0a5a07c479686a711ae1e6c01981e30b3607c446b803d0b422fb45f28be90562282442d805717ca235c2d0817503b5015e5f88b971262069c45c8b1713360c344c4898b08ee06e40c681e4806738542f58aff09da016c019807b0e6e245c7ad8b1d171e2c8c23680210b1e2afc02b41db83b62f920f8c1e317d220ec4938bf083c72fa4113413d95fe214c46b863509c619bc09a8615074a06bc49289210999016e57f85eb11ae166c2d08a21027a1eac02d41db95fe072c4d281ee810b2fc47f0855b0f6a02120e7c03d17da073c0f18b7b0b42166c2ed87ab03b5078e1328be883b72dec2ed87a90bad073e5f6803d16f6073c2d0859b0bb61ea43d58c170e9e26fa0e7cbe50b5506fe389876e836b258c3f8412b82562ea20d6c629175d068e0758bbe833300f45f781990b42166c0d1847111ca237c5e080f317d9068e5f781990b362bdc2d081a317de2f945f482b1007a06642cd8a490b422fb407987ab01661ea460b8865119228240e589ce8347069c5f8419997d20992063cb55018d02567988094807b06645e2803c833300f45f4859904c905ae0da868d04f502ce5f780b3112606aa089c635074a068a082c3fb053613a2020c6d5100900f60828be702d6211c01e85eb008219ac453840308f22fbc2c984370922044c5f3803d0082229c5f7816b0bd6211c0cc8aad17d205a45f54199807a05ac02086ff17ce11e44538bef17da10dc2c9840302be0e442af8be882272fc44c9816101d2202c2058beb0c520e0c1c8868717da1594514841f1172146c50c888f07b5028e5568b5f140501060b58a6717ce05ac3d38be5014600f4082804117da044c5f78491031628dc57f848e8317200c46b82bd15fe1fbc4ad415f908e2fac0cc863514422a3c5be866f1406067c31541138e9e14aa051cbed0f4e196c4c5881f015a3322020c67b01462fbc5f5816917d100f65f3816b0f4e211c089803d17da01045f487a70846157c5f784310316164c1c88beb16fa326a020cbf1165222e4368830f00822d14367403d82d60414089866b17ce1e9c5f6803d17da044c5f3816b020a108c5f7815e807b2fc45f481971326169459488b9007a26b428d80e9103e115c05683b311ae30dc08c8944831719ac3d3884701be14b446b8717168a0b5451a856f107e05a40e68af10caa2faa08cc6270231057e46b88fd033205a45f4411382d6299c5f481bf0b262f9c0b587a70abe110c089818b02fa058c221855f0b26057c57b86bf0722278436c418b97de0e443e78bea822706fc2218be90abe164c5f3816b17da04140d681bf08862f945f481750a06164c0b58be717da287c0af83830316252c2a3871b058633240fe8113019906b65f78391035906fe2cb81db02c62f9c0b58be514ce2fa40e78bef0862157c423839117d618d45108a8f13ce2df40df41db82d62f945338be90b2e)) (q (ReplayFast.packedGroup 6 0x3e340c08e87036615d46028f6b021221ec48c82f30055033e5f283d51186140c22381c919a502ee150862f132101ae5f28af706822b9c13b88c903fd01667f2805880cb079c7338e7080bb2f9c42985eb142a069405d405986ae019201ec01500d6310c03585a1007a2f9c5be8059101603ac42986350cde17ac00a821b04ea2fb44b985db17d232cc5b58a6102722fc42b2812f10762c1c0dd841b00ba00142f4406b802a01ac10c8be880d700545f48217042a00f45f3805917da25cc31a821b16fa17ac510811715fe221c0678b970bf62fc44d0883a80b300545f4803d17ce08645be806b04362fb44b98887172e2fc408e80590efe2fbc147845c80b303a45cb8bf10aca25cc10b8215118e310410d8123185a244c5308bef036a258c02c85c9088a08e4624411d84322df410d8973110e2e5c5f882170c6a0ec44708bc3012e297452f8bef1906265c4da89c7048207ac0da8283123503fe2f5885315fe1c0c07c406b807a2f9c00a821b17d208645be8bed12e6221c5cb883b17e100f601e806b08b900f65f4803d1076249c5f840e397e23f842ad8468807b005401e821917d1033e4638122807b01ac22e8bed002a2fa410b8215019e2fac10d803d118e2fc44d18122807b258c01e40cf802a033c19c8333118a2fa2067c0cf02462faa067cbe717de005410d809717d901ae035801504322fa2035c59b00d60cdc0918bea80d72fb40358bef17d62fa45f380cf002a310450a88e10f462fc420d80e9051e258c0aa88c50bd6214c03184cb0239033e3d1837a80d701ac5f68be7002a086c04bcbc301e501ae2cd833702462faa01ecc4112c2231200ac015007a287c5f6403d97da00f40358be70a5a00543d38847178a025c46b80cf0e2e037c3358b210ade04c40748a3514be2fa416a851b15e220fc314881f10c61a3c05680e116e604ea070c09d0b06230403484f4819f36341708be51c5619dc3e0842117ce00f403580150c4a2fbc3d38bc5012e1a245f8855b1fc21a9c79680b11f9e3e344238fff1e3a2fa473f80210f0e1e6c0678a61146a297c052817101c21c3400a40e1907e0af438882d50a360a1440f8da1015a022437485650f321f7c7ad815b08da24740138b1b04ce03544078a4b1cce14e47438c890319029646b852d0f4e211c5e280a50bd61c3457f88cb0fc2262c39a891711162c74114848a819f01ac00a8bc50f8d025e00a8be700d600f4067841b016218945f78bc50b4a2fc44b188470f4e1c5c0748be901c628d441f80e11142025c141871104de01a40558808812f297c20d82d50a360a1440f80970369038e035801501be033a04bc063012d038638b87a7178a211c51a883f14c203a42d28bf1075600d457f86c30e962a44142898b103e025c51889fa819f00545f4883b14cd02c63d38bc517d62df431a8a8f0f3225cc2ed839705aa28d44de881e814b1e9c5e281150fc2305c15e86dc80d72fb400a8a1f00d5028e3cf857e813f03a4051406b802a2f1407180a5002a00f40958be7019e02c45f6809f17d20b0c5f78b970f322fac26e8b290cd61e9c423859b01d20ab403581051142235c03e86c3072622dc28d80ff07ad027e33587a7013d02c605280e3002a00f45f38bed0cd602c407040e38b36038c5f440ff81d20a1422b8629103e1dc43aa80ad0efa0e8c29a8c3681c700540958be7014a19ac5f880e301d2028e2f582c317de137442382ad05662284149829b03aa01f45f58a2116fa18d4051407d9a1e1054066807d02cd038e5f6801517ce029433587ff007a00543d386ff0bd6211c32d898b0c521d8c3fc868710d6289c50e80ff16e62e3c44340e18f4e211c2f586ff02c222dc28d8a5907ae32cc51b862916ee2dcc3b18687143a03fa052c01514ce166c01e8015029a2f940958bef02e210bc5f3814917d2038c1428be517de2f14281842f09ba2fb43d382bf02ea1c6c31b837700d204f43888beb05aa0e1425880a501c100265f68141001105362cd8015029a18e45f8414d802a2f1401e801517ce2fa40a6816b00132f9428185eb17da1e9c423852d146a235c004870d15fe12dc2ed89170a16273a0b5c14d17ce00545e287a70fc105365f3801517da00f40a080150c7205320a0c82b106217ac3d38847146a235c57f861f096e176c48b8b0d163a08a433640a7814e0504168414d819e1a9c7968f1d1b1a0b845f28e2b0cee1f0421080210f0e1e6c70a873702562f9c6d0819511b22a4c3ce880b1eb625bc0c28015057a3dac2818be902ea2fbc217855b057e2fb401e8fcf1f1a3f845e2814d14ea05f40ae8551035e17b42ba81bd0aca21ec0e381090ba105360678be502562f9c2818be902ea2fbc21782bf002a2fb401e87a714ea17b42b2814d027e026c46b8ac918c105360c5814d13120b544ae405195fe230c02883bd089d033e00a812b17ce00f40b580cf178a2fb45f78973173e0a3c5f840cf908e17ac55680cf0dfe100c20d833717da059c0af40cf819e2f920b5c33708362fac0b3c59b01d2126a01bcf6b006e2fb206cc0d9062504f64b98bc51709029e6d08e7f1b1a1cdc73389ed17d2029c3b6412b807a2fb400a862517cd044e7ad8d8d165a06847bd8f7d07a603641a6831512521eca063c03b0a3e203200ac01517cd01160c38f6f018d005600a8bed007a1e8c00a8bed0256) (ReplayFast.packedGroup 6 0x2bfc48b802d1346294c5cb8f8d1b4200fc01e802d162e2fb400a821b1346008c46b8be7022a214c5f5802b10fe00ec5f4402b802a086c5f38bed004600ac5f7842f005a2c5c46b80e917d62fa410a821707aa2ed43b8826f06e201a43be8136807f3ffc22e81a7024e38ac5dd870f00da1cdc28d8bef1f9e399c0ca88870ab608dc5b98abf164625bc63c81850fa210b448c8f5f030e2d54233840f069208943238ff708a63f4c0898f6b1edd00ee10a821700ad00b601185eb11ae2bfc48b8be710a638545f6801504363f840168fe1004600f446b8be71eb61a9c7968ea71e3a36341708e1503ce1f0421083510f3611b442980e917da2fac00a821b00562fbc7e7803b10fe017436a8b2111fa36847c680650aea1aa455f896f030a10b45f48215042e399c3b8877d186e05fc7b5861d10f60d0c035403b802a086c5f38bed004600ac5f7842f01d22fac5f282b70a060a2c5f48215042e0b0c1ea89cf0ee20dc405c898f023e13640b28932805b3ffc22e8be51c561cdc0368bef0ab62fa400d8ac3007600fc28f86bb0e1e1be430687550f1a1e243c5866d0c52273c5dd8508803700f47ad8ea71b1a0b840118e1503ce1f0400a8bed04362f9c0368fcf17d2399c11b8abf12de39c408a86a71e5a3c7421083510f3611b4074804f15fe2f9c42985eb002a28544c28bc300be04cc641895307660004459801b09962314057802c809f3e340278f5f123220142b380250d5e36840c4406d90a61d3c36081ad035500ae2918adf01e5008e011803d002a2fa410b821517da2fac10d88d7164200ac5f881970732268c368845d00af22e45cb80e90ee21df40b382450a360512022cb9716f606fc28d88868057008c22e8beb00562fbc082803d00462fb446b88fd164200545f48217042a03a45f3877109ba10bc27e864f0efa134c2d9885b008a1c54036898500ad01b65f784dd05862fac07481d500f901ae5aa880511562464179808480af2fbc10d87191786017c32e82d50d9212c400088b313ee1184462810103a62ad2022cbef085e085410b8771043618bc05d80e7118a0dc417487bf0f9900ae011845d17da2f9c00a821b01e62dec01e874f0046235c47e8b2117d2085c10a80e917d61dc456f84fd0efa216c02284ab01d61c5435f82010c1a18a4015875e808b00f45f380150436292457b8b7b11ae23f43608190805717dc36440239eb600f43538f2d1d4e3c74170801517d2399c09483510f3611b416c8be51c5619dc11b8abf12de06147388be7188203a4429890b17da086c0158fff00ae00545f3803d17da2fa47338be505c238ac33b8e711eb63a9c16c8237157e25bc3538f2d1e3a04a41a8879b08da06140158fff01d2214c10d80891cfe3a1c01189a31f1a01142ad806b00e6058c3f980c5180a24647af818716aa01b47b58f6e80e7005410d8be7007a2fb40748be918822f94429802317d63d6c75382e11cce0b647158677046e2afc4b786a71e5a3c7409483510f3611b40c28e71005601140358b170112235c27e8073002a086c5f3803d17da03a45f48be510a6008c7ad8ea705c2399c16c8e2b0cee08dc55f896f0d4e3cb478e812906a21e6c23681851ce200ac73f804500d6156c4d18f8d1d0e02247ff815d02fe2ac40628c0512323d7c0c38b5500da3dac7b740738766033c46080a900d21704286847d0129015e5f88fdf1346294c5cb8f8d03020c340398bef1f9e39fc7438057030a3d6c0ae82a102fe2ac460289191ebe02f202bc0cf0152368441b801d00ad01ce58b8b9714a614b43a78b7b01e6180403588871776075c4c5838b0372306a035cb17172e294c5bd80eb110e26340358a9d03be25a2035caf711ae0ecc0c1841f10d1011600a821b172e294c46b8be717de1d3c5bd8887131601aa011c01517d2399c5f282e11c5619dc7388e7f1d0e02245f3803d17da3d6c75382d9046e2afc4b786a71e5a3c7409483510f3611b40c2802b1ffe214c10d8fe10046058c3f980c5180a24647af818700e6156c022801511ae2f9c10d874f16f62924100862900d501167e78f6b0145008e7f0801517d2399c5f282e11c5619dc7388e7f1d0e02245f3803d17da3d6c75382d9046e2afc4b786a71e5a3c7409483510f3611b40c2802b1ffe214c48580451fc23d6c01e86a71e5a3c746c682e11cce04a41a8879b08da06145f38015043605740bf8ab1018a187460289191ebe061c03980eb0046190c08b834c808b0ecc022855b012e2fa47158be51216005473382e10cee39c401e8f5b1d4e0b6411b8abf12de2f9c5f686a71e5a3c7409483510f3611b40c2802b1ffe022473f8e87008a0ecc46b885304361d3c57b8a4910ce29b45d7862900d5025e04b8f5f1232368400e40979f9e3f847ff803d1eb61a9c7968ea71e3a0b84733812906a21e6c23682d917ca38ac33b8237157e25bc02781331f19011601e8be71eb61a9c7968ea71e3a0b8400a8e6702520d443cd846d17da086c5f78fcd012e3e347b580451ebe24646d0801c808b0614216804f008a3dbc25383d31659045e1dc8da10e7103ae31788d70a5a03cc57b87b102f62eec53685f910cd01ce5f78fcd01e61ca403940cf962e235c1d98c5c8057235c07484fd1882085c10a8f5b17d63a9c10d87710efa033c5f88fdf11722c5c434864b13462e5c4a68ab11cfe)))) (q (q (q (ReplayFast.packedGroup 6 0x2afc43e8e7f00e22fbc5f8800902f23ffc5f4855b17ce3f3c7ad8bed1fc2009452e8a5f10763cb43398da108da065474385670e863284733802b1f1a11a400b80131ebe27b434e8c3f0c320d2a03acbef17ca05bc5f58c4706e20224275817505660bbc1fc895d12b216cc03c854f0faa2dbc10d808706ee01d2012c06b17ca2fa45f8807117de00240bc82b317d62f9c5f6807d17ca2fc45f68beb00e22fbc5f38be900d625742b2800902ea0acc17783f911ae2bfc4d2802519fe1bec04080611531020e0358ea717ca0b847158677115e2afc43e8e7f00e22fbc5f8800902f23ffc5f482b30ab62f9c7e78f5b17d62fb47f084eb011220ec485805d1cce19cc2d980791ce211b47b585291d0e1e7c03e8a5d14be368400e874310f60d3c3da840f055208943238ff711562d540158f8c80fb153c5f881750faa17cc5b7821b0f561ea4292825a80d72f940048bed131626240388bef17e205e41a0806b14c22bfc308406b97da262c4c483411eb63a9c6c682e117ca38ac33b887d115e2afc0048beb01d226144c6812d0ce611b47968f8d1cfe01c45f78bf102f23ffc5f4855b1f9e3f840358e150e6e0b943a18ca1030a11a42168f5f0f6a0d2c20782a9044a191c7fb88ab16aa36847b5801701b221ea02ec43314c22f940ba8c4700ba1fc4462847b072901ae5f58bef17ca05e403c854b0a9a01ac464868080f32f945f58bef05de0fe42758089188e05bc1b8836c80d72f94074806b139e24b463e8b0880e301c45f3407395f2032a038c07117da03cc3d487ab1492171c3a7886e80e32fb45f3859b01d203cc078406b97ca0ac44e781cb141101964c6898513c501765f284eb139e072c0e288e3049a176a02cc009121a0cd202bc7750ef20922028c0e50781013e5f784eb0b6500fe3bb85e50b4500f67968098806f3f4c02c40318e1e177a016cbe50112064a00dcbef17ca13ac0448d10802b214c2f58a150349002600a801b05022fa400a821900122fb45f3801b002a086c01880370cd600b428d8092806f006c5f3801504362fb45f4800900622f9401b8b970c2e2f140c088590562112c388403180122fa45f68be70036211c01e8015043600c446b852d178a00fc33580df0e2e2c8409889d10ade09fc51a862913163344578883f0d1e0804056886316e6038201fcbe5003600240188be917ce0ac45f8817511ae211c2f586bb11961c3457f88c90ca21cf2018c01b17ce002401888470e2e00ee2f58aff01f100c65f28be917da006c5f8800901362f9c3128bef0fae0cf400a850302ea0ac40f48031118900de5e286888013006c31c8be9002a086401e88d717d22fb45f3801b108e005410d8bc5001219ac59080e9006e00245f6801b17ce02c45f4803d005e005201bc9d10ade196c314898b19a2240c22b80ad11820464399402f84362f140748b210cd604343ff8a35050a262c140821508ae1dc43be873280132f9400d8bc517da2f9c004802f001200545f4801b17ce2fc45f6862501620a044238bc517ca0ac40ba8bef143e235c2f5870d15fe1f1c0748515042a04145308a3503d2273c1be806103a207141b882bb07d500be43c80a48013005410d8be900362f9c4238bc517ca0ac45f6862517de14b4058803d11ae2fc4217850300122fc45f2850317ce2fb400d862517de10bc00a821b17d2211c5e282b102ea00f405888d709ba23dc0f488c319fe01a405d83b311822ae456487610962071423040098756045400485eb0e1a2bfc36187e1058e245c01a80e90fba0a0410b89cf057a08a43b887970e2213bc3be802f0a3601445de845705a900ce46b8951161a2302016c6b10725006e00a801b04322fa2012cbe517e2269407a4023944200ca00dc01b0b3613b400a8bed17ce086c29680230c6a2df44b98887172a2e3c20480248047006c2cd845d007a1a9c7968ea71e3a3634170801517d2399c09483510f363d6c23682d917ca38ac33b8237157e25bc0c28e71003616845f6859b1b422fc45f3821b01e63f3c5f78fff0b22162413a802315fe2f9c42985eb17ca05d446b8015142a017c0d2866105aa26944df81e9000223b2011cf8d01c610b47af89190046399c5f28d8d05c238ac33b8e711b423a9c4858805006e0352011ce150e6e008a015cc8300bd006e00d8bed12e62f9c5be8635002a086c2968887172a2e3c204802591ae04d2011c567100a062401289110d5d006e5f5803d17ce00545f680e90046214c0158bf1172e22e400d845d165205845f48215042e1dc43be82450a3621fc46b81b280372fb40158bf1172e3f7c7ad803d0d4e3cb47538f1d1b1a0b840118e1503ce1f0421083510f3611b42f58be7002a086c5f28e2b0e6e399c11b8abf12de06140168fff19f214b446b8aff14a606040368f8d122e069c4ce801b17de3f3c2168bbb1b423fbc1038079031212d413e87d1028e1ecc48c834d1ebe190c0c3835d00e100b65f280231c2a38ac39b82b717da00ac5f888b9172e3f7c2f580e917d62f9c00a821b0a5a235c57f8a53162e060448b830f02ee00b401d89890212262c046801b06822eec1038791006900ee2968b970baa221c4b58bbb16e615ec01a402d83de020c261877c80573d6c01e86a71e5a3a9c78e8d8d05c2008c70a81e70f8210841a8879b08da17ac5f68be7002a086c29688d7022a) (ReplayFast.packedGroup 6 0x8cc503807900ea282c50b87df05aa13bc314822b0d1d003e0078be68027286c277400f8026003c2d080e901e1003e5f68025001e004c5d88cc717c22df431a8853025e20a401b400f81d2004c2d080f1001e00945f4800917d6004c2d08bc300461c0c5908cc717e20074074885317da00f400788a7004500f646b88fd08ba2b0c22a81f7065610bc2e586c30efa0dcc27287150032125c05d402381d2004c2d080f10026331c5d88853004a2fb4011863516fa2f840978829006d008e0118fcf002600245f8801d0b422f945e18f8d02f23ffc0078e151c561cdc2ad82e103ce1f040128f2d1d4e2fb47f08beb1eb6399c27b82371ed62afc339846d1cfe0b943a1843f023617441a5887b1ef63df41e989eb13e20f342e98740806f288446b85eb15fe19bc29780d7134e1a6c34c803309dd008e00985a101d203c4007806d17d9007607480130b4203c45f6800f00da2fba007c037004a004c2d08ea717da3f845f8800905c2331c5e18f8d007a38a402487c10046156c5f48265042a24b4733821b09ee08dc7388abf0ce600fc5f58f590d6e25cc5be8be108da39fc7438f6b0f3e003c5f68025002616845f48009006e2f0c0118265042a24b401f877e801f3f3c00e8beb04ca002449684eb01d22b74217845109a6014c1738531055e26e44da800f0fed00767ff85d110f61d0c602820f1b42007201fcb2107f2300c007804711ae23044aa835a8047004c2d08bef17d2008c132821b0c75008e6c6803d00920b843e08ea717da009400985a1001200dc0748bef17d2399c27b8237157e19cc7388bc304ca24b41fa821b042a0acc5bd8fcd1c523e345908cc71fc22fc45f58f5b07f2300c3be849b08da0fbc0078047156a3dac20e898d0c9e0a2c0888b69053636846d98e7f093e035402083890e860614216845d17863e345dd8bb11e5a2b74460893f115a26e43048f7d077221ec1a58b551ebe22ac011403d97da03a40098bc30b422fc400482b7188e0a2c14388530c9e03c414d803d09d62fa4157892d147e0b9c21983f517d62d8c4b9863511f61dfc232803f10bd00f65f680130b422f0c5f7803d0efd00fe20e82b8807b03a40048c47147e0abc5f4403797ca0adc5f88089002616845f68009198e2f0c07485ab188e0a2c42980f1006e277c0978be117d21b0c2b282af02ea24b41fa859d007a13ac4ac82e70b8232dc23588230b4e144405b82f5005900f631d8bee806f2f9400985a101d200246238bc317d628fc1578be880473fdc7b780228057214c01f4025802616840048bf1004a2f0c190812317d62fb45f38b7d18ee31444c68635072e28a41ba886117762ec45f4885300561c0c02b80170c46106c07482b317de00241328039055e13ac10d80bf105217ec2328243000617944d385c1020e183a015cbf117d220ea013cbeb0c6a0c1c4bb83a6804b2fb400985a11786002419081230efe2f9a011cb2d006d004e0098be6802f214c5be8973144224e4262805912ed004e5f8806b00262df45f6897317d2005c0118be5004e054453f87ab14c2221c5ca870310a62df431a89730a5a288457f8025084a1bf2013c02700462f9400b801317da2fa44b9842917e201ac2e3885314420434629896511fa2984012854080473a9c0098bed002e009c4b9842917e201ac5f7855b1f9e2df400481791b423dac01581510f5601c44438f8d17da2e3c5ca8fff1b1a0b8470a81e710fa22bc55f86731e5a214c73f8be90c6a1adc7f0852d0d4e288457f85eb0cde235c23c8e2b0e6e06547438567007a32843cf842d0f6a103c15482250c8e3fdc4558b5510f61fd41a5804f0bd62e3c5ca88531b661a742ff869700461e2c35d8730809f0c4c36d8bdd12222c8c15280d680572fb400989730852171c42986350a5a19bc629834112ca00d4445819f045e008c07e869509dd009e5f48bf100d62fbc004802b08ba20ea00bc02717da004c4b98429010229740388be917e201ac23c8a2114c22fbc004859b0656114400b8838804f2fb40098973085201cc0408a5d00e23e345308da11cfe2f946c682e11c5619dc5f48e671ce23a1c753887d00422afc339800917e201ac5f78c471ed605e47ff816f12160224796855b1f9e2fb400986b71fc2007401e8ca10f3e10b43da840f055208943238ff711562d5443d8743082e3d641a582ef009e0dc4041802705da0bac05582170769020e73f8be917aa09e42ab83b88103004c5f68be912e610a45f8806b16fa00244ae85db14fe17cc10d86210b8e01fc6298ac680ff2fa41598bef09d62fc45f2808902ea311c1ca852512b21fc42e082e70b4e16b417a827880fb01fc1d1407397d22fc40358bef051e11e441d4071942228bc4758c83140d00c6429803080d72fb400989730f0229243d584110c4201ca015c42f0642166c26d89ae802f00245f784eb05de03a41fc859b06562b6416180c3020a193c27e885f09a6216c4e9854b09e5004e009801714c2043200bc01317d22fc40388beb17da005c52e80258e062f9c4298b2100122fbc17780e907f2235c22e8481011600ec19584db0b961df46018c77186e0a0c19882a10c5e2f046884017821a004e0358be500e22fbc5f8800902f22fa40ba82b317ce004c530895d12b201840f488c911ae2e62009ce2b1b1a020c70a87371d4e2f941708677115e)) (q (ReplayFast.packedGroup 6 0xd45298b970a5a03a44298aff0bd6249c01588d718ee01ec5dd8b171172049c384870f04d2146c1968c4700c21df4434802f036617e428686bb018d00d60168be90b2e03a42784033917228bc4758b17172e294c01789ff1731000e0748003055d00be52a81b2805b2f94015c0011632235c244402798de0004004800304ca0abc10d8215125a0a0c022803f17dd009619680ee80472fac5f6802317ca00045298b7d12e62e5c473802510da32b4093402597d2086428b40238002294c0008703024d007679680ec8037143c15a8090803302145f740178b2e03da009c2151141003e57e80d08007004451f4001801e00040018bf108862fa42af8013002e2fbc10c8390802f003c00080090006149c5f8844301921b62001c00f17e22fa400080170026000400780091492000c59080c918d2236c2604003801e00041c18be900262fc40048be5043e0afc10c80e91426000c007801301d2235c5f4821914922f0c14a8c8a8007000c334844d083a10545a380770eb2296a00bc16917dd004e2cb800e800727a46344001801e165c5f4800f00020864132400197da2f9c5f4800f0432003c5f88be900020afc5098beb197e02b419d800317d610445c3884712e61e9c44d86b904e2052c40e812e8007003c2cb8beb17d2000415f8bf1001e32fc056833b108e2df431a87a70f921ad42e386bb0e1a2fbc542821f02be2f14386800f17e2002429f8171189e1cb43978ae313d228d4283400197d2003c10c800117ca2f9c5f58717002d00065f3884717d6009c009800f17e22fa42af8bef08622df400d812f0012000419584eb1756194c07489730566000c22882e7003100065f28be717d618d438b80270026003c5f88be90abe2fbc2188b7d00362f1400484eb1756194c42380e912e62c844ef812f056600040a7815914be070c197800300320e3400e8c6d106630944d385b080072fac31a8be901560e3c1288c6d04ba000c612400197d2004c5f78bf111422fac5428009001e0acc5f38847003604bc3e7843109d62eac3298be501d2157c0138b7d12e600045e2871717d2003c5f88009050a02ac1c785c70cae094433489d116a22084313814b100d000600c89e900020e34011401997d203a43f8832d0032097412783a302da09aa00dc7a717cd004e00d8beb08222f9c5c38be50e2e211c0128973178a16ec47a874d15ea2bbc47786b904e228dc40f883f137a218c00985be804b1e9c5f3401b804e2fc45f5800f088625cc00484e100360cac5f38be50f4e2fac2088b870e2e18d44238bc511ea134c02a879300a6289436986b90f9e28dc012883e804f165c0074025874a19544da89b91281008e51b801d908e2fac31a875b0dce0dbc0f684ac80372fc45f4883b17d2003c10c8bf1001e006c004832117d2008c0ba851300ce26c45f5802517ce00745f784310d26124c2af8823058a0afc54289f90b9e07d405c83fe803b2fac31a884915f200c45c386c100561af41d287c9182225cc00e40258b2e003a011c41b00120c8400d884917d6003c5f286ff17ce03a407d8b7d12e62bfc013401d912a1b4a00dc01b001e2fc45f48beb00120c8400e8bef17ce00e410c88a116fa25cc1d48c510f4e0dba00ec77f17cd006e2cb800f97ce003c22e859b0039003e0048be500462fbc007801d0f4e006c38685a117da2fc40128a350fc20af40bc8be9107620444c586290ac21c34423851d0bd600d40198b1d0d0e08a44544025801e1e9c00e85a117da176c00d800917e20094007801d0b42008c5f789c50011009612686c30755006e5f2802317de2fc400484eb003a168400788470f4e2fb45f482b1005e2f940118bef17e22fa4012800f0e1a002400e85a1108e1e9c5f682ef07f2311c3e38a61146a1f8415e828102de20441b8898b0c52207c00d80ad005a01f41ec402f97d625cc4278799175629cc1408273114a013412e812e805b2fa45f88b6b11f601fa012cbe50012008c5f7817917e1008e007862517d900760078bed0162003c00e8b210046196c32f86588047003c5f6801d004600241fc8c77108e1e9c5e28be90c4a2fc43f08901004a297c16a851b08ae00b4590809b11ae17ac57f83b30a8a2302016c00907f231dc5908717178a211c28e809f007600ba012c00f003a2f140864023803a022c5f6401d97da003c0588be517da003c3128bef17e200240bc8025146a008c7c68bed001e18945f78bf100122f940bc8bc507f231dc00e8da11c2a36347158737032a0b8433b87c10d522364012842106aa211c3d3870d0ab63f843f082bd1022262c3148457005a00dc5f18f5a806f19cc7b58fff0e1a18947e78bc508da1d0c0c2852d0a3a2bfc01985d1163a12e443d402d9cfe36846c680a6804b003c5e287c68047003c50f8bec803b2fc45f6800f0c4a2fbc3d3800909d600745f5897316fa2eac4278be911f629cc5f28be902ea0afc42387a7011204bc2ce825d005900765f28009188e2fb4007862517de13ac5e287a717e200743318a35147e176c126815703aa09bc341806f166d0076007870d17e22f940448009188e2fb43128bef05de13ac5e287a70fc20af400e8a3f17d21fc44628285011e27e440885c103aa12c422f401d97ca003c3d38bc50fc20af43868bed0c4a2fbc5f8800902f2211c4c28be900ba23ac5178a851116) (ReplayFast.packedGroup 6 0x3740028be9001a2f94590800b10ee005c46d88ca802f235c0028bf117d208640068be501ba002c00e8beb16fa2fb41448b210e0625cc00c8bf1000a2fa40058401001a2f9406e801d17d62fb410c8973056621dc2af80f10fd62d4400f80170c4e28bc29b401f97ca2c8438181c1169a17d4417819d1066180c41687fc803b2c8438180348033048401884c48017235c5f4800501ba2fc40068be504320a24005887717da2c8421d8bef0922006419f802c803300345f28be9000a03745f882190512002c0198bec802f2fac5f683a5002e201a005c44316421c0c1c188d702d22d1c5f7854f14922be4360801f13861cec0cd8982801326140134005801a2f9422e800917da00144b98b7d17d200345f28b2101ba002c00c832b067a0cfc27187e9084e342c2fb86591a0500665f680090065005e4b98b7d0c660e5a004c00d17ca002422e400f90b62114145400997da00144b98b7d001a2f9400588fd17e22fb4002897317d22df406e80f10606002c0068be516421c0c1d2800907020e6c1cf801717de10bc57f800f0efa12ec19f852108c2340c24c86c3108e06dc0c7400f97e22fbc2178bed12e62df407888fb16421ccc1508633059a06c426688bb05a6003c67686c31446039c44f400f85422fbc21784fd1a06216c07381b70d86288a004cbed12e62df406e80f1110e2e542b08bf111f60c0c00583fd001a2f945908785006e2fbc217800917de10bc19585b708a100263998633059a06c426688bb0012130c322877080132df406e80f10c660b3440b8aff07fa1e141818973001a2f9459083e70f9a003c50680090d9a012c2e589430bde2d0200bc30301ba03c40148038801723bc474802e800b235c0068be508ba2fb40068be511fa2fac00b8381070a2fa45f68bf1001a2f9459080dd0aea3684002800d17ca03740788beb070226345f6817f1562002c0608bc5021a1ffc51a845680173dac7ad800d1c2a0b6c27f8e2900422f9436a8c95068a39fc5f48e6713da00ac644874310f6002c1aa8673198203745f680f100523f3c1a78bf117de10bc1508beb1fc23a9c27e8d030772216c073801d0b823dbc1ae88ab00322cb41a98f8d0c822f0c1a685b709b6119433a805e800b09ec002803917de10bc3998d0b0c4e1df4034833f0ee212f44628102807300345f28b2101ba18942e587710efa1c52004cbc516420022014c6250d8230e43d8401797da00345f288fd17da2fac1fe87851eb6003470a82db09fe38a40108e7f17d23dac5f88be51642002c36a80dd0aea368407882c3060632540158e67068a27b41aa8673198200dc5f7842f0476005c43880cd09860cf419f877115fe1ccc44f88c502a6340c0b986c305120a5c5e281b70a32217c0868b430bc600a431e87fe802f2fb45f5857507fa1e140068be516421c545f680dd01e226145e18beb006e3f3c7ad8f6b001a2f94590817f156232243a1887b069e00245f58bef04763f3c7ad8fe117e2037475384fd07720a5c00e80171ede0d341ae864111560d4c00c4009801220cc2de84a4802f2fbc217832b05de136c08f801709a500de18180dd001a2f9431280c90b9621ca01ac8d702d2181c5f7403391ae00345f288fd164203745f5854116fa25cc018c407084e189c38a402f97822e6a016cbeb13ce2df421383b3186e23042fa85f70a821fa41388957083d00ae7148e15192a0b6c5f286d50dee399c4e04027931a21c2012c8b9172e2ca412280238a3606ca00bcbef103623e4279400395fe16040018bea802b2c1c2bc40098ff625b4332866705a9000e5068570800300542cd8015000600045f6801700462f9c3d181248007008c5f6801700022f9c3d18009002a0cac5298b17000622e45cb816701d2189c03280f112ba2da456e802f0012005426d8001085e11cc2694003802e2fbc5f38bed17d200045cb8b7b1482009c0598001002e2fb40128be517ce18943d180230012311c00140278f56262c5b44025802e2f9c5f6862500021e8c01180e9004e03c40188044802f2fb400a8017004a0024191802317d200b45178001162e22e4475893f00d200ac5da8a670432089a016c0090a4e005200bc01717d100ae00a84370012136c01680c904ad005e5f2802317ce002400a801705c6214c2f58aff0a31005e0118025002a086421b800117da15245cb8009002e087419188b9162e00ac475805106ca252c4c28181064900ae00a8023001203a405040178012008c00b80150012008c2938be5004a10dc17785490066005400480230a4e08640154033985600b60008b2917da22e45cb88eb130a0c943688aaf14a62a52012cbe9043200945f7802b97ce2fb4000825f04c9009601180090a4e0052011cbe700462fac01280e917da000452980f110d900962cd801480472fa45f58bed01d200542ca8be7000215ac63a400b8f86002a00acbe717da008c00a80250e3a1c7c18f8bcb0cc60d62012c01500462f2c00088eb1335008e0118bed002a00045298b970f4e2f1409f8505178a235c4bf4023802a000400480e90b2e008c1fc83830612009446d832704422c5c533859700022fa40b4860517dd008e5f68015000215ac5f54015804600045f48bed00561e8c00a8bef0002002400b81690065005600a8001048e0d0458b873e80572fb45f4802d0562008c000800907f2))) (q (q (ReplayFast.packedGroup 4 0x27448286ee802307842fb8c6b039a18b44de8201104e16ba007c00317d2037405a400b97d2000c14c80dd0dc500160028bec800f108c05a400597de2fa4001862516a5000e001800d01fe2f92001c00317da001406e800d17ca002c57f85810f5e186c003400b80062fb4002800d17ca1e8c57f8581000e235c0018bed0f4600140068be516320494244400797d615045be8a290fd21ee402d4003801a2f9422e8be9001a2f945f680050016310410b8215000e00345f2800301ba0014178821b17e22f0c21e800d17ca03245f7850112c6231410589670836018c00a823f1011000e5f58b7d0005001e00b80dd066e104c5f8801b001a2f943818c7f17460044105836b06ce003c26f85ef15fe26dc39a8bef0ef610bc11d870510be050c2e08297000d002e5f68005001a2f9400c800507fa002c3dc4019802e2fac5be800d00062f9200bcaff0b02150451487b8801700345f28bf101ba03245f78555085e258c15983030dc6036c069896704de2c5444f40058016001410c8be8800b001400b8be917d62fb42b58226802f002c0028bed001a2f9459083fd0706235c2738bed117224fc2fb8161172e008a005c00514a600345f2816117da1c0c06e8be90016086c10b821510da2fac46b8127004a1dc43be400b97d2001431c8226800b) (ReplayFast.packedGroup 3 0x211c31a85fd08c900260018b52800f0014001829901ba0ff45f682f1000e2fbc004800717de00145f680030f462fc44b1899f021d002642b838509fa088c0498bf100262d2a003cbed000618945a9400580060a640028c8717d100160068be5001e00145908bc50a3900165f6800d17ca03740018be9001e1c5c003800b042a085c3b88bc50436001459080110ee22f9438b8b21178a09b406e800901262fc42178a1f0b660ff414c80dd135228f424d80431332039c0888a4518160e74085401197d600cc5be89730f32213c55e8011178a1bb44b98b7d0262235c38b8b21104a218c41982010c5a31ac0d485f70592)) (q (ReplayFast.packedGroup 1 0x2fa45f6800717d62df4002800301ba00345f282f100121c5c3d38bc50c4a024c1858b8517de2fc45308565051e2c1c4b380d30b8215e4464856d1602) (ReplayFast.packedGroup 0 0x2f9c000800d0006166c22e8be480072fa40018299000a0374646400591ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808000000a000004020006000000000000000084000000810040080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808000000a000004020006000000000000000084000000810040080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808000000a000004020006000000000000000084000000810040080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 42, 52, 59, 86, 91, 157, 158, 173, 182, 205, 207, 235, 243] 0x808000000a000004020006000000000000000084000000810040080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
